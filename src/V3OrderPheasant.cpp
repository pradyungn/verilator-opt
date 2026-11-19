// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Pheasant activity gating of ordered logic
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
// Pheasant (with -fpheasant) orders the logic of a region, like
// V3OrderSerial, but groups it into 'supernodes', each executed as one unit.
// A gated supernode is skipped while none of the variables it reads were
// written with a different value since it last ran, which is tracked with a
// 'clean' flag per gated supernode. Writers within the region compare the
// variables they write and clear the flags of the gated supernodes reading
// them on a change. As writes from outside the region are not tracked, logic
// reading a variable written outside the region is never gated; PheasantCtx
// holds those variables. Only pure combinational logic is gated.
//
// Supernodes are built on an OrderMTaskGraph of the region, starting with
// one MTask per logic vertex, by merging gated MTasks of the same sensitivity
// domain that are likely to be activated together, following the grouping
// rules of GSIM (Wang et al.): a vertex with a single successor is merged
// with it (rule 1), a vertex with a single predecessor is merged with it
// (rule 2), and siblings with the same predecessors are merged (rule 3). A
// merge is only done if it keeps the MTask graph acyclic, so each supernode
// can be emitted contiguously, in a topological order of the supernodes.
//
// The groups are then partitioned with Kernighan's optimal sequential
// partitioning: taking a topological order that keeps chains together, each
// maximal run of gated groups of one domain is cut into contiguous segments of
// at most --pheasant-partition-size logic vertices, with the fewest dependencies between
// segments, and each segment becomes a supernode. A contiguous segment of a
// topological order is convex, so this keeps the graph acyclic.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3GraphStream.h"
#include "V3InstrCount.h"
#include "V3OrderCFuncEmitter.h"
#include "V3OrderInternal.h"
#include "V3OrderMTaskGraph.h"
#include "V3Sched.h"
#include "V3Stats.h"

#include <limits>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

using VarScopeSet = std::unordered_set<const AstVarScope*>;
using Parts = V3Order::PheasantCtx::Parts;
using WriteMap = std::unordered_map<AstVarScope*, Parts>;  // Variable -> parts written
constexpr uint32_t WHOLE = std::numeric_limits<uint32_t>::max();  // Last part of a whole variable

// shortcut: fixed limit; tune once runtime skip rates are measured
constexpr int MAX_COMPARE_WIDTH = 256;  // Wider outputs notify their readers on every write
constexpr size_t MAX_SIBLING_PREDS = 32;  // Rule 3 ignores MTasks with more predecessors

//######################################################################
// Collect the variables accessed by some logic, including by code it calls, and whether it may
// be skipped while the variables it reads are unchanged

class OrderPheasantAccessVisitor final : public VNVisitorConst {
    // NODE STATE
    //  AstCFunc::user1()   -> bool: Already visited
    const VNUser1InUse m_user1InUse;

    // TYPES
public:
    struct Options final {
        bool m_follow = true;  // Visit the functions called
        bool m_intoCoroutines = true;  // ... including coroutines
        std::unordered_set<const AstCFunc*>* m_calleesp = nullptr;  // Collect the called functions
    };

private:
    // STATE
    VarScopeSet& m_reads;  // The variables read
    WriteMap& m_writes;  // The variables written, and their parts written
    const Options& m_opts;
    bool m_skippable = true;  // A deterministic function of the variables in m_reads only

    // METHODS
    // Kinds of node computing a deterministic result of their operands and the variables they
    // reference. Anything else (system tasks, raw C++, runtime state, ...) may depend on, or
    // change, what is not tracked.
    static bool deterministic(const AstNode* nodep) {
        return VN_IS(nodep, NodeBiop) || VN_IS(nodep, NodeUniop) || VN_IS(nodep, NodeTriop)
               || VN_IS(nodep, NodeQuadop) || VN_IS(nodep, NodeSel) || VN_IS(nodep, NodeVarRef)
               || VN_IS(nodep, Const) || VN_IS(nodep, StructSel) || VN_IS(nodep, ConsArray)
               || VN_IS(nodep, ExprStmt) || VN_IS(nodep, NodeCCall)
               || (VN_IS(nodep, NodeAssign) && !VN_IS(nodep, AssignForce)) || VN_IS(nodep, If)
               || VN_IS(nodep, Case) || VN_IS(nodep, CaseItem) || VN_IS(nodep, Loop)
               || VN_IS(nodep, LoopTest) || VN_IS(nodep, JumpBlock) || VN_IS(nodep, JumpGo)
               || VN_IS(nodep, CReturn) || VN_IS(nodep, Comment) || VN_IS(nodep, StmtExpr)
               || VN_IS(nodep, NodeProcedure) || VN_IS(nodep, CFunc) || VN_IS(nodep, Var)
               || VN_IS(nodep, NodeDType) || VN_IS(nodep, NodeRange) || VN_IS(nodep, SenTree)
               || VN_IS(nodep, SenItem);
    }
    void checkSkippable(AstNode* nodep) {
        // Random is impure here, as skipping it would change the random sequence; time is not a
        // function of the variables read
        if (!deterministic(nodep) || !nodep->isPure() || VN_IS(nodep, Rand)
            || VN_IS(nodep, RandRNG)) {
            m_skippable = false;
        }
    }
    void iterateFunc(AstCFunc* funcp) {
        if (!m_opts.m_intoCoroutines && funcp->isCoroutine()) return;
        if (m_opts.m_calleesp) m_opts.m_calleesp->emplace(funcp);
        if (m_opts.m_follow && !funcp->user1SetOnce()) iterateConst(funcp);
    }
    // Record a write of a constant part of a variable. Returns false if 'fromp' is not one.
    bool writePart(AstNodeExpr* fromp, AstNodeExpr* idxp, uint32_t width) {
        const AstNodeVarRef* const refp = VN_CAST(fromp, NodeVarRef);
        const AstConst* const constp = VN_CAST(idxp, Const);
        if (!refp || !constp || !refp->access().isWriteOnly()) return false;
        const uint32_t lo = constp->toUInt();
        m_writes[refp->varScopep()].emplace_back(lo, lo + width - 1);
        return true;
    }

    // VISITORS
    void visit(AstNodeVarRef* nodep) override {
        if (nodep->access().isReadOrRW()) m_reads.emplace(nodep->varScopep());
        if (nodep->access().isWriteOrRW()) m_writes[nodep->varScopep()].emplace_back(0, WHOLE);
        iterateChildrenConst(nodep);
    }
    void visit(AstSel* nodep) override {
        if (!writePart(nodep->fromp(), nodep->lsbp(), nodep->widthConst())) {
            visit(static_cast<AstNode*>(nodep));
        }
    }
    void visit(AstArraySel* nodep) override {
        if (!writePart(nodep->fromp(), nodep->bitp(), 1)) visit(static_cast<AstNode*>(nodep));
    }
    void visit(AstNodeCCall* nodep) override {
        checkSkippable(nodep);
        iterateChildrenConst(nodep);
        iterateFunc(nodep->funcp());
    }
    void visit(AstAddrOfCFunc* nodep) override { iterateFunc(nodep->funcp()); }
    void visit(AstNbaEnqueue* nodep) override {
        checkSkippable(nodep);
        iterateChildrenConst(nodep);
        iterateFunc(nodep->funcp());
    }
    void visit(AstMemberRef* nodep) override {
        // A class object member is not a variable scope, so its accesses are not tracked
        m_skippable = false;
        iterateChildrenConst(nodep);
    }
    void visit(AstNode* nodep) override {
        checkSkippable(nodep);
        iterateChildrenConst(nodep);
    }

    // CONSTRUCTOR
    OrderPheasantAccessVisitor(VarScopeSet& reads, WriteMap& writes, const Options& opts)
        : m_reads{reads}
        , m_writes{writes}
        , m_opts{opts} {}

public:
    // Add the variables 'nodep' accesses to 'reads' and 'writes'. Returns whether it may be
    // skipped while the variables it reads are unchanged.
    static bool apply(AstNode* nodep, VarScopeSet& reads, WriteMap& writes, const Options& opts) {
        OrderPheasantAccessVisitor visitor{reads, writes, opts};
        visitor.iterateConst(nodep);
        return visitor.m_skippable;
    }
    static bool apply(AstNode* nodep, VarScopeSet& reads, WriteMap& writes) {
        return apply(nodep, reads, writes, Options{});
    }
};

//######################################################################

// A logic vertex of the region
struct PheasantVertex final {
    const OrderLogicVertex* m_logicp;  // The logic
    VarScopeSet m_reads;  // Variables it reads
    WriteMap m_writes;  // Variables it writes, and their parts written
    bool m_gateable;  // Its logic alone could be gated
    LogicMTask* m_mtaskp;  // The MTask it starts in
    uint64_t m_cost;  // Static cost of its logic
    size_t m_supernode = 0;  // Index of the supernode it ends up in
};

// What the grouping needs to know of an MTask
struct PheasantGroup final {
    const OrderDomain* m_domainp;  // Sensitivity domain of all its logic
    bool m_gated;  // All its logic can be gated
};

// A variable written by a supernode and read by other, gated supernodes
struct PheasantOutput final {
    AstVarScope* m_vscp;  // The variable
    bool m_compared;  // Notify only on a change, otherwise on every run
    std::vector<int> m_consumers;  // Clean flags of the gated supernodes reading it
};

// A supernode, in emission order
struct PheasantSupernode final {
    bool m_gated;  // Skipped while clean
    uint64_t m_cost;  // Static cost of its logic
    int m_flag = -1;  // Index of its clean flag, if gated
    bool m_ranUsed = false;  // Gated, and records whether it ran for commits gated on it
    std::vector<int> m_runIf;  // Commits only: run only if one of these gated supernodes ran
    std::vector<PheasantOutput> m_outputs;  // Its outputs, in a stable order
};

bool isExternallyWritten(const AstVarScope* vscp, const V3Order::PheasantCtx& ctx) {
    const AstVar* const varp = vscp->varp();
    return ctx.m_externalWrites.count(vscp)  //
           || (varp->isPrimaryIO() && varp->isNonOutput())  //
           || varp->isSigUserRWPublic()  //
           || varp->isForceable()  //
           || varp->isWrittenByDpi()  //
           || varp->isWrittenBySuspendable()  //
           || varp->sensIfacep() || varp->isVirtIface();
}

// Why the given logic cannot be gated, or nullptr if it can be
const char* ungatedReason(const OrderLogicVertex* lvtxp, bool skippable, const VarScopeSet& reads,
                          const V3Order::PheasantCtx& ctx) {
    const AstNodeProcedure* const procp = lvtxp->nodep();
    if (VN_IS(procp, AlwaysPre)) return "pre";
    if (VN_IS(procp, AlwaysPost)) return "post";
    if (lvtxp->hybridp()) return "hybrid";
    if (procp->isSuspendable() || !skippable) return "impure";
    for (const AstVarScope* const vscp : reads) {
        if (isExternallyWritten(vscp, ctx)) return "external input";
    }
    return nullptr;
}

// Skipping a clocked body leaves its targets unchanged under every V3Delayed scheme: its
// AlwaysPre/AlwaysPost logic then commits nothing new. That is only correct if the targets still
// hold what the body last committed, so ungate a body unless it is the sole writer of what it
// writes (other than that logic), and of what the AlwaysPost logic reading those commits.
// Multiple drivers of clocked logic are common (e.g. memories), so this ungates, not errors.
void ungateSharedClocked(std::vector<PheasantVertex>& vertices,
                         std::unordered_map<const LogicMTask*, PheasantGroup>& groups,
                         std::map<std::string, uint64_t>& ungatedCost,
                         const V3Order::PheasantCtx& ctx) {
    std::unordered_map<const AstVarScope*, std::vector<size_t>> writers;  // Var -> vertices
    std::unordered_map<const AstVarScope*, std::vector<size_t>> postReaders;  // Var -> vertices
    const auto isPrePost = [&](size_t i) {
        const AstNodeProcedure* const procp = vertices[i].m_logicp->nodep();
        return VN_IS(procp, AlwaysPre) || VN_IS(procp, AlwaysPost);
    };
    for (size_t i = 0; i < vertices.size(); ++i) {
        for (const auto& vscpParts : vertices[i].m_writes) writers[vscpParts.first].push_back(i);
        if (!VN_IS(vertices[i].m_logicp->nodep(), AlwaysPost)) continue;
        for (const AstVarScope* const vscp : vertices[i].m_reads) postReaders[vscp].push_back(i);
    }
    for (size_t b = 0; b < vertices.size(); ++b) {
        PheasantVertex& body = vertices[b];
        if (!body.m_gateable || body.m_logicp->comb()) continue;
        // Whether only 'body' and AlwaysPre/AlwaysPost logic write 'vscp'
        const auto onlyBodyWrites = [&](const AstVarScope* vscp) {
            const auto it = writers.find(vscp);
            return it == writers.end()
                   || std::all_of(it->second.begin(), it->second.end(),
                                  [&](size_t w) { return w == b || isPrePost(w); });
        };
        // Whether AlwaysPost 'p' commits only what 'body' and AlwaysPre/AlwaysPost logic wrote
        const auto commitsOnlyBody = [&](size_t p) {
            const PheasantVertex& post = vertices[p];
            return std::all_of(post.m_reads.begin(), post.m_reads.end(),
                               [&](const AstVarScope* vscp) {
                                   return post.m_writes.count(const_cast<AstVarScope*>(vscp))
                                          || onlyBodyWrites(vscp);
                               });
        };
        bool sole = true;
        for (const auto& vscpParts : body.m_writes) {
            const AstVarScope* const targetp = vscpParts.first;
            if (targetp->varp()->isFuncLocal()) continue;
            if (isExternallyWritten(targetp, ctx) || !onlyBodyWrites(targetp)) {
                sole = false;
                break;
            }
            const auto rit = postReaders.find(targetp);
            if (rit == postReaders.end()) continue;
            for (const size_t p : rit->second) {
                // The commit and every other writer of what it updates depend only on 'body'
                for (const auto& committed : vertices[p].m_writes) {
                    const auto wit = writers.find(committed.first);
                    sole = sole && !isExternallyWritten(committed.first, ctx)
                           && std::all_of(wit->second.begin(), wit->second.end(), [&](size_t w) {
                                  return w == b
                                         || (VN_IS(vertices[w].m_logicp->nodep(), AlwaysPost)
                                             && commitsOnlyBody(w));
                              });
                }
            }
            if (!sole) break;
        }
        if (sole) continue;
        body.m_gateable = false;
        groups.at(body.m_mtaskp).m_gated = false;
        ungatedCost["clocked, shared target"] += body.m_cost;
    }
}

// Sort and merge overlapping intervals
void mergeParts(Parts& parts) {
    std::sort(parts.begin(), parts.end());
    size_t n = 0;
    for (const std::pair<uint32_t, uint32_t>& part : parts) {
        if (n && part.first <= parts[n - 1].second) {
            parts[n - 1].second = std::max(parts[n - 1].second, part.second);
        } else {
            parts[n++] = part;
        }
    }
    parts.resize(n);
}

// Skipping gateable logic leaves the variables it writes unchanged, which is only correct if
// nothing else writes the same parts of them. Such multiple drivers are not supported.
void checkSoleWriters(const std::vector<PheasantVertex>& vertices,
                      const V3Order::PheasantCtx& ctx) {
    // A part written by a writer, and the writing vertex if gateable
    struct Part final {
        uint32_t m_lo;
        uint32_t m_hi;
        const PheasantVertex* m_gateablep;
        bool operator<(const Part& other) const { return m_lo < other.m_lo; }
    };
    // Variables written by gateable logic -> the parts written by each writer
    std::unordered_map<const AstVarScope*, std::vector<Part>> varParts;
    for (const PheasantVertex& vtx : vertices) {
        if (!vtx.m_gateable || !vtx.m_logicp->comb()) continue;
        for (const auto& vscpParts : vtx.m_writes) {
            // Function locals are temporaries of each call, not state shared between writers
            if (!vscpParts.first->varp()->isFuncLocal()) varParts[vscpParts.first];
        }
    }
    const auto addParts
        = [&](std::vector<Part>& allParts, Parts parts, const PheasantVertex* gateablep) {
              mergeParts(parts);
              for (const auto& part : parts)
                  allParts.push_back({part.first, part.second, gateablep});
          };
    for (const PheasantVertex& vtx : vertices) {
        for (const auto& vscpParts : vtx.m_writes) {
            const auto it = varParts.find(vscpParts.first);
            if (it == varParts.end()) continue;
            const bool gateableComb = vtx.m_gateable && vtx.m_logicp->comb();
            addParts(it->second, vscpParts.second, gateableComb ? &vtx : nullptr);
        }
    }
    for (auto& vscpParts : varParts) {
        const auto it = ctx.m_externalWriteParts.find(vscpParts.first);
        if (it != ctx.m_externalWriteParts.end()) addParts(vscpParts.second, it->second, nullptr);
    }
    // Sweep each variable's parts in order: the parts of one writer are disjoint, so a part
    // starting before the end of an earlier one overlaps a part of another writer
    for (auto& vscpParts : varParts) {
        std::vector<Part>& parts = vscpParts.second;
        std::sort(parts.begin(), parts.end());
        int64_t maxHi = -1;  // Highest end of earlier parts
        int64_t maxGateableHi = -1;  // Highest end of earlier parts of gateable logic
        const PheasantVertex* maxGateablep = nullptr;  // Gateable writer of that part
        for (const Part& part : parts) {
            const PheasantVertex* const overlappingp = part.m_gateablep && maxHi >= part.m_lo
                                                           ? part.m_gateablep
                                                       : maxGateableHi >= part.m_lo ? maxGateablep
                                                                                    : nullptr;
            if (overlappingp) {
                overlappingp->m_logicp->nodep()->v3error(
                    "Unsupported: -fpheasant with a variable written by combinational logic "
                    "and also by other logic: "
                    << vscpParts.first->varp()->prettyNameQ());
                break;
            }
            maxHi = std::max<int64_t>(maxHi, part.m_hi);
            if (part.m_gateablep && part.m_hi > maxGateableHi) {
                maxGateableHi = part.m_hi;
                maxGateablep = part.m_gateablep;
            }
        }
    }
}

//######################################################################
// Merge gated MTasks following the GSIM grouping rules, then by sequential partitioning

class PheasantGrouper final {
    OrderMTaskGraph& m_graph;  // The graph being grouped
    std::unordered_map<const LogicMTask*, PheasantGroup>& m_groups;  // Group of each MTask
    const uint64_t m_maxCost = v3Global.opt.pheasantPartitionSize();  // Most cost per supernode
    std::array<size_t, 4> m_merges{};  // Number of merges by each rule, and sequential
    size_t m_cut = 0;  // Dependencies between segments of the sequential partitioning
    std::vector<LogicMTask*> m_order;  // The topological order partitioned

    bool isLogic(const LogicMTask* mtaskp) const {
        return mtaskp != m_graph.entryp() && mtaskp != m_graph.exitp();
    }
    bool alive(const LogicMTask* mtaskp) const { return m_groups.count(mtaskp); }
    bool compatible(LogicMTask* ap, LogicMTask* bp) const {
        if (!isLogic(ap) || !isLogic(bp)) return false;
        const PheasantGroup& a = m_groups.at(ap);
        const PheasantGroup& b = m_groups.at(bp);
        return a.m_gated && b.m_gated && a.m_domainp == b.m_domainp
               && (ap == bp || ap->cost() + bp->cost() <= m_maxCost);
    }
    void merge(LogicMTask* recipientp, LogicMTask* donorp, size_t rule) {
        m_groups.erase(donorp);
        m_graph.mergeMTasks(recipientp, donorp);
        ++m_merges[rule];
    }
    // Rule 1 and 2: merge along the only edge out of (N_Way FORWARD) or into (REVERSE) 'mtaskp',
    // keeping 'mtaskp'
    template <GraphWay::en N_Way>
    bool mergeSingle(LogicMTask* mtaskp) {
        auto& edges = mtaskp->edges<N_Way>();
        if (!edges.hasSingleElement()) return false;
        MTaskEdge* const edgep = static_cast<MTaskEdge*>(edges.frontp());
        LogicMTask* const otherp = edgep->furtherMTaskp<N_Way>();
        if (!compatible(mtaskp, otherp)
            || m_graph.pathExists(edgep->fromMTaskp(), edgep->toMTaskp(), edgep)) {
            return false;
        }
        merge(mtaskp, otherp, N_Way == GraphWay::FORWARD ? 0 : 1);
        return true;
    }
    // Rule 3: merge successors of 'mtaskp' that have the same predecessors
    bool mergeSiblings(LogicMTask* mtaskp) {
        std::map<std::vector<uint32_t>, LogicMTask*> byPreds;  // Predecessor ids -> first sibling
        std::vector<std::pair<LogicMTask*, LogicMTask*>> pairs;
        for (V3GraphEdge& edge : mtaskp->outEdges()) {
            LogicMTask* const childp = static_cast<MTaskEdge&>(edge).toMTaskp();
            if (!compatible(childp, childp)) continue;
            // shortcut: skip large fan-in, as listing it for each parent would be quadratic
            if (childp->inEdges().size() > MAX_SIBLING_PREDS) continue;
            std::vector<uint32_t> preds;
            for (V3GraphEdge& inEdge : childp->inEdges()) {
                preds.push_back(static_cast<MTaskEdge&>(inEdge).fromMTaskp()->id());
            }
            std::sort(preds.begin(), preds.end());
            const auto pair = byPreds.emplace(std::move(preds), childp);
            if (!pair.second) pairs.emplace_back(pair.first->second, childp);
        }
        bool changed = false;
        for (const auto& pair : pairs) {
            LogicMTask* const ap = pair.first;
            LogicMTask* const bp = pair.second;
            if (!alive(ap) || !alive(bp) || !compatible(ap, bp)) continue;
            if (m_graph.pathExists(ap, bp, nullptr) || m_graph.pathExists(bp, ap, nullptr))
                continue;
            merge(ap, bp, 2);
            changed = true;
        }
        return changed;
    }

    // A topological order that keeps chains together: Kahn's algorithm, continuing with a
    // successor of the last ordered MTask whenever one is ready
    std::vector<LogicMTask*> depthFirstOrder() {
        std::unordered_map<const LogicMTask*, size_t> nPending;
        std::vector<LogicMTask*> stack;
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            LogicMTask* const mtaskp = vtx.as<LogicMTask>();
            const size_t n = mtaskp->inEdges().size();
            nPending.emplace(mtaskp, n);
            if (!n) stack.push_back(mtaskp);
        }
        std::vector<LogicMTask*> order;
        while (!stack.empty()) {
            LogicMTask* const mtaskp = stack.back();
            stack.pop_back();
            order.push_back(mtaskp);
            std::vector<LogicMTask*> ready;
            for (V3GraphEdge& edge : mtaskp->outEdges()) {
                LogicMTask* const top = static_cast<MTaskEdge&>(edge).toMTaskp();
                if (!--nPending.at(top)) ready.push_back(top);
            }
            // Lowest id on top of the stack, so it is ordered next
            std::sort(ready.begin(), ready.end(), [](const LogicMTask* ap, const LogicMTask* bp) {
                return ap->id() > bp->id();
            });
            stack.insert(stack.end(), ready.begin(), ready.end());
        }
        return order;
    }

    // Kernighan's optimal sequential partitioning of 'run' into contiguous segments of at most
    // m_maxCost static cost, with the fewest dependencies between segments. Merges each.
    // 'run' is m_order[runEnd - run.size(), runEnd); the MTasks merged away are cleared there.
    void partitionRun(const std::vector<LogicMTask*>& run, size_t runEnd) {
        const size_t n = run.size();
        if (n < 2) return;
        std::unordered_map<const LogicMTask*, size_t> index;
        for (size_t i = 0; i < n; ++i) index.emplace(run[i], i);
        std::vector<std::vector<size_t>> nbrs(n);  // Dependencies within the run, by index
        for (size_t i = 0; i < n; ++i) {
            for (V3GraphEdge& edge : run[i]->outEdges()) {
                const auto it = index.find(static_cast<MTaskEdge&>(edge).toMTaskp());
                if (it == index.end()) continue;
                nbrs[i].push_back(it->second);
                nbrs[it->second].push_back(i);
            }
        }
        // best[j]: fewest dependencies cut partitioning run[0, j); start[j]: its last segment
        std::vector<size_t> best(n + 1, std::numeric_limits<size_t>::max());
        std::vector<size_t> start(n + 1, 0);
        best[0] = 0;
        for (size_t j = 1; j <= n; ++j) {
            uint64_t cost = 0;
            size_t cut = 0;  // Dependencies between run[0, i) and the segment run[i, j)
            for (size_t i = j; i-- > 0;) {
                cost += run[i]->cost();
                if (cost > m_maxCost && i + 1 < j) break;  // Over-size MTask is a segment alone
                // shortcut: bounds the MTasks without cost per segment, so the window stays
                // linear; raise if segments end up cut early by long runs of them
                if (j - i > 4 * m_maxCost) break;
                for (const size_t k : nbrs[i]) {
                    if (k < i) {
                        ++cut;
                    } else if (k < j) {
                        --cut;
                    }
                }
                if (best[i] + cut < best[j]) {
                    best[j] = best[i] + cut;
                    start[j] = i;
                }
            }
        }
        m_cut += best[n];
        for (size_t j = n; j > 0; j = start[j]) {
            for (size_t i = start[j] + 1; i < j; ++i) {
                merge(run[start[j]], run[i], 3);
                m_order[runEnd - n + i] = nullptr;
            }
        }
    }

    // Partition each maximal run of gated MTasks of one domain in a topological order
    void partitionSequentially() {
        std::vector<LogicMTask*> run;
        const OrderDomain* runDomainp = nullptr;
        m_order = depthFirstOrder();
        for (size_t pos = 0; pos < m_order.size(); ++pos) {
            LogicMTask* const mtaskp = m_order[pos];
            const bool gated = isLogic(mtaskp) && m_groups.at(mtaskp).m_gated;
            if (!gated || m_groups.at(mtaskp).m_domainp != runDomainp) {
                partitionRun(run, pos);
                run.clear();
            }
            if (!gated) continue;
            runDomainp = m_groups.at(mtaskp).m_domainp;
            run.push_back(mtaskp);
        }
        partitionRun(run, m_order.size());
    }

    PheasantGrouper(OrderMTaskGraph& graph,
                    std::unordered_map<const LogicMTask*, PheasantGroup>& groups)
        : m_graph{graph}
        , m_groups{groups} {
        // Repeat until no rule applies, as each merge can enable others
        bool changed = true;
        while (changed) {
            changed = false;
            std::vector<LogicMTask*> mtaskps;
            for (V3GraphVertex& vtx : m_graph.vertices()) mtaskps.push_back(vtx.as<LogicMTask>());
            for (LogicMTask* const mtaskp : mtaskps) {
                if (isLogic(mtaskp) && !alive(mtaskp)) continue;  // Merged away
                if (isLogic(mtaskp)) {
                    while (mergeSingle<GraphWay::FORWARD>(mtaskp)) changed = true;
                    while (mergeSingle<GraphWay::REVERSE>(mtaskp)) changed = true;
                }
                if (mergeSiblings(mtaskp)) changed = true;
            }
        }
        partitionSequentially();
        V3Stats::addStat("Pheasant, merges, GSIM rule 1", m_merges[0]);
        V3Stats::addStat("Pheasant, merges, GSIM rule 2", m_merges[1]);
        V3Stats::addStat("Pheasant, merges, GSIM rule 3", m_merges[2]);
        V3Stats::addStat("Pheasant, merges, sequential", m_merges[3]);
        V3Stats::addStat("Pheasant, sequential partitioning cut", m_cut);
    }

public:
    // Group the MTasks, removing those merged away from 'groups'. Returns a topological order of
    // the remaining MTasks: the order partitioned, as each segment merged is contiguous in it.
    static std::vector<LogicMTask*>
    apply(OrderMTaskGraph& graph, std::unordered_map<const LogicMTask*, PheasantGroup>& groups) {
        PheasantGrouper grouper{graph, groups};
        std::vector<LogicMTask*>& order = grouper.m_order;
        order.erase(std::remove(order.begin(), order.end(), nullptr), order.end());
        return std::move(order);
    }
};

//######################################################################

// Number the clean flags of the gated supernodes, and find the outputs of all supernodes
size_t addFlagsAndOutputs(std::vector<PheasantSupernode>& supernodes,
                          const std::vector<PheasantVertex>& vertices) {
    size_t nFlags = 0;
    for (PheasantSupernode& sn : supernodes) {
        if (sn.m_gated) sn.m_flag = nFlags++;
    }
    std::unordered_map<const AstVarScope*, std::set<int>> readerFlags;  // Var -> gated readers
    for (const PheasantVertex& vtx : vertices) {
        const int flag = supernodes[vtx.m_supernode].m_flag;
        if (flag < 0) continue;
        for (const AstVarScope* const vscp : vtx.m_reads) readerFlags[vscp].emplace(flag);
    }
    // Variables a gated supernode reads as state kept from its previous run: read by clocked
    // logic, or by logic that also writes them. A change to these must wake the supernode itself.
    std::vector<VarScopeSet> carried(supernodes.size());
    for (const PheasantVertex& vtx : vertices) {
        if (supernodes[vtx.m_supernode].m_flag < 0) continue;
        for (const AstVarScope* const vscp : vtx.m_reads) {
            if (!vtx.m_logicp->comb() || vtx.m_writes.count(const_cast<AstVarScope*>(vscp))) {
                carried[vtx.m_supernode].emplace(vscp);
            }
        }
    }
    // Supernode -> its outputs -> flags of their consumers
    std::vector<std::map<AstVarScope*, std::set<int>>> snOutputs(supernodes.size());
    for (const PheasantVertex& vtx : vertices) {
        const int flag = supernodes[vtx.m_supernode].m_flag;
        for (const auto& vscpParts : vtx.m_writes) {
            const auto it = readerFlags.find(vscpParts.first);
            if (it == readerFlags.end()) continue;
            std::set<int>& consumers = snOutputs[vtx.m_supernode][vscpParts.first];
            const bool selfToo = carried[vtx.m_supernode].count(vscpParts.first);
            for (const int consumer : it->second) {
                if (consumer != flag || selfToo) consumers.emplace(consumer);
            }
        }
    }
    for (size_t i = 0; i < supernodes.size(); ++i) {
        for (const auto& vscpConsumers : snOutputs[i]) {
            if (vscpConsumers.second.empty()) continue;
            AstVarScope* const vscp = vscpConsumers.first;
            const AstNodeDType* const dtypep = vscp->varp()->dtypep()->skipRefp();
            const bool compared
                = dtypep->isIntegralOrPacked() && dtypep->width() <= MAX_COMPARE_WIDTH;
            supernodes[i].m_outputs.push_back(
                {vscp, compared, {vscpConsumers.second.begin(), vscpConsumers.second.end()}});
        }
        // Sort by name, not by pointer, for stable output
        std::sort(supernodes[i].m_outputs.begin(), supernodes[i].m_outputs.end(),
                  [](const PheasantOutput& a, const PheasantOutput& b) {
                      const AstVarScope* const ap = a.m_vscp;
                      const AstVarScope* const bp = b.m_vscp;
                      if (ap->scopep()->name() != bp->scopep()->name()) {
                          return ap->scopep()->name() < bp->scopep()->name();
                      }
                      return ap->varp()->name() < bp->varp()->name();
                  });
    }
    return nFlags;
}

// A commit (AlwaysPost) writes back an unchanged value unless a body writing what it reads ran
// in this evaluation. Gate each supernode of only commits on its bodies having run, so skipped
// bodies also skip their commits, and the compares and notifications of those.
void addCommitGates(std::vector<PheasantSupernode>& supernodes,
                    const std::vector<PheasantVertex>& vertices, const V3Order::PheasantCtx& ctx) {
    std::unordered_map<const AstVarScope*, std::vector<size_t>> writers;  // Var -> vertices
    for (size_t i = 0; i < vertices.size(); ++i) {
        for (const auto& vscpParts : vertices[i].m_writes) writers[vscpParts.first].push_back(i);
    }
    std::vector<std::set<int>> runIf(supernodes.size());
    std::vector<bool> commitsOnly(supernodes.size(), true);
    for (const PheasantVertex& vtx : vertices) {
        const size_t sn = vtx.m_supernode;
        if (!commitsOnly[sn]) continue;
        const AstNodeProcedure* const procp = vtx.m_logicp->nodep();
        bool ok = VN_IS(procp, AlwaysPost) && !supernodes[sn].m_gated;
        for (const AstVarScope* const vscp : vtx.m_reads) {
            if (!ok) break;
            if (isExternallyWritten(vscp, ctx)) ok = false;
            const auto it = writers.find(vscp);
            if (it == writers.end()) continue;
            for (const size_t w : it->second) {
                const PheasantVertex& wVtx = vertices[w];
                if (&wVtx == &vtx || VN_IS(wVtx.m_logicp->nodep(), AlwaysPre)) continue;
                // The body's 'ran' record is only current if it is evaluated with the commit
                const PheasantSupernode& wSn = supernodes[wVtx.m_supernode];
                if (wSn.m_flag < 0 || wVtx.m_logicp->domainp() != vtx.m_logicp->domainp()) {
                    ok = false;
                    break;
                }
                runIf[sn].emplace(wSn.m_flag);
            }
        }
        if (!ok) commitsOnly[sn] = false;
    }
    std::unordered_map<int, size_t> flagSupernode;
    for (size_t i = 0; i < supernodes.size(); ++i) {
        if (supernodes[i].m_flag >= 0) flagSupernode.emplace(supernodes[i].m_flag, i);
    }
    for (size_t i = 0; i < supernodes.size(); ++i) {
        if (!commitsOnly[i] || runIf[i].empty()) continue;
        supernodes[i].m_runIf.assign(runIf[i].begin(), runIf[i].end());
        for (const int flag : runIf[i]) supernodes[flagSupernode.at(flag)].m_ranUsed = true;
    }
}

// Emits the logic of the region, gating it by supernode
class PheasantEmitter final {
    V3OrderCFuncEmitter& m_emitter;  // The underlying function emitter
    AstVarScope* const
        m_flagsVscp;  // The clean flags, or nullptr if there are no gated supernodes
    AstVarScope* const m_ranVscp;  // Whether each gated supernode ran, or nullptr if unused
    size_t m_nLocals = 0;  // Old value locals created, for unique names

    AstNodeExpr* flagp(int flag, VAccess access, bool ran = false) const {
        FileLine* const flp = m_flagsVscp->fileline();
        AstVarScope* const vscp = ran ? m_ranVscp : m_flagsVscp;
        return new AstArraySel{flp, new AstVarRef{flp, vscp, access}, flag};
    }
    AstNodeStmt* setFlag(int flag, bool clean) const {
        FileLine* const flp = m_flagsVscp->fileline();
        AstConst* const valuep = clean ? new AstConst{flp, AstConst::BitTrue{}}
                                       : new AstConst{flp, AstConst::BitFalse{}};
        return new AstAssign{flp, flagp(flag, VAccess::WRITE), valuep};
    }
    AstVarScope* newLocal(AstCFunc* funcp, AstNodeDType* dtypep) {
        FileLine* const flp = funcp->fileline();
        const std::string name = "__VpheasantOld" + std::to_string(m_nLocals++);
        AstVar* const varp = new AstVar{flp, VVarType::BLOCKTEMP, name, dtypep};
        varp->funcLocal(true);
        varp->noReset(true);
        funcp->addVarsp(varp);
        AstVarScope* const vscp = new AstVarScope{flp, funcp->scopep(), varp};
        funcp->scopep()->addVarsp(vscp);
        return vscp;
    }

public:
    PheasantEmitter(V3OrderCFuncEmitter& emitter, AstVarScope* flagsVscp, AstVarScope* ranVscp)
        : m_emitter{emitter}
        , m_flagsVscp{flagsVscp}
        , m_ranVscp{ranVscp} {}

    // Whether 'sn' needs gating or notification code around its logic
    static bool needsCode(const PheasantSupernode& sn) {
        return sn.m_gated || !sn.m_runIf.empty() || !sn.m_outputs.empty();
    }

    // Start 'sn', whose first logic is 'lVtxp'. Returns the old value locals of its outputs.
    std::vector<AstVarScope*> begin(const PheasantSupernode& sn, const OrderLogicVertex* lVtxp) {
        FileLine* const flp = m_flagsVscp ? m_flagsVscp->fileline() : nullptr;
        AstNodeExpr* condp = nullptr;
        AstNodeStmt* prep = nullptr;
        if (sn.m_gated && sn.m_ranUsed) {
            // ran[k] = !clean[k]; if (ran[k]) ...
            prep = new AstAssign{flp, flagp(sn.m_flag, VAccess::WRITE, true),
                                 new AstLogNot{flp, flagp(sn.m_flag, VAccess::READ)}};
            condp = flagp(sn.m_flag, VAccess::READ, true);
        } else if (sn.m_gated) {
            condp = new AstLogNot{flp, flagp(sn.m_flag, VAccess::READ)};
        }
        for (const int flag : sn.m_runIf) {
            AstNodeExpr* const ranp = flagp(flag, VAccess::READ, true);
            condp = condp ? new AstLogOr{flp, condp, ranp} : ranp;
        }
        AstCFunc* const funcp = m_emitter.beginSupernode(lVtxp, condp, prep);
        AstNodeStmt* stmtsp = sn.m_gated ? setFlag(sn.m_flag, true) : nullptr;
        std::vector<AstVarScope*> olds;
        for (const PheasantOutput& output : sn.m_outputs) {
            if (!output.m_compared) {
                olds.push_back(nullptr);
                continue;
            }
            AstVarScope* const oldVscp = newLocal(funcp, output.m_vscp->varp()->dtypep());
            olds.push_back(oldVscp);
            FileLine* const flp = output.m_vscp->fileline();
            stmtsp = AstNode::addNext(
                stmtsp, new AstAssign{flp, new AstVarRef{flp, oldVscp, VAccess::WRITE},
                                      new AstVarRef{flp, output.m_vscp, VAccess::READ}});
        }
        if (stmtsp) m_emitter.addStmts(stmtsp);
        return olds;
    }

    // Finish 'sn', notifying the consumers of its outputs
    void end(const PheasantSupernode& sn, const std::vector<AstVarScope*>& olds) {
        AstNodeStmt* stmtsp = nullptr;
        for (size_t i = 0; i < sn.m_outputs.size(); ++i) {
            const PheasantOutput& output = sn.m_outputs[i];
            FileLine* const flp = output.m_vscp->fileline();
            AstNodeStmt* notifyp = nullptr;
            for (const int consumer : output.m_consumers) {
                if (!output.m_compared) {
                    notifyp = AstNode::addNext(notifyp, setFlag(consumer, false));
                    continue;
                }
                // Branchless, as the outcome is hard to predict: clean[c] &= (x == old)
                AstNodeExpr* const samep
                    = new AstEq{flp, new AstVarRef{flp, output.m_vscp, VAccess::READ},
                                new AstVarRef{flp, olds[i], VAccess::READ}};
                AstNodeExpr* const cleanp = flagp(consumer, VAccess::READ);
                AstAnd* const andp = new AstAnd{flp, cleanp, samep};
                andp->dtypeFrom(cleanp);
                notifyp = AstNode::addNext(
                    notifyp, new AstAssign{flp, flagp(consumer, VAccess::WRITE), andp});
            }
            stmtsp = AstNode::addNext(stmtsp, notifyp);
        }
        m_emitter.endSupernode(stmtsp);
    }
};

void addStats(const std::vector<PheasantSupernode>& supernodes,
              const std::vector<PheasantVertex>& vertices,
              const std::map<std::string, uint64_t>& ungatedCost) {
    // Logic dependencies through variables written and read within the region
    std::unordered_map<const AstVarScope*, std::vector<size_t>> readers;  // Var -> vertices
    for (size_t i = 0; i < vertices.size(); ++i) {
        for (const AstVarScope* const vscp : vertices[i].m_reads) readers[vscp].push_back(i);
    }
    std::vector<std::set<size_t>> succs(vertices.size());
    std::vector<std::set<size_t>> preds(vertices.size());
    for (size_t i = 0; i < vertices.size(); ++i) {
        for (const auto& vscpParts : vertices[i].m_writes) {
            const auto it = readers.find(vscpParts.first);
            if (it == readers.end()) continue;
            for (const size_t j : it->second) {
                if (j == i) continue;
                succs[i].insert(j);
                preds[j].insert(i);
            }
        }
    }
    // GSIM rule pairs between gated logic left in different supernodes
    size_t nRule1Split = 0;
    size_t nRule2Split = 0;
    const auto gatedVtx = [&](size_t i) { return supernodes[vertices[i].m_supernode].m_gated; };
    for (size_t i = 0; i < vertices.size(); ++i) {
        if (!gatedVtx(i)) continue;
        const size_t sn = vertices[i].m_supernode;
        if (succs[i].size() == 1 && gatedVtx(*succs[i].begin())
            && vertices[*succs[i].begin()].m_supernode != sn) {
            ++nRule1Split;
        }
        if (preds[i].size() == 1 && gatedVtx(*preds[i].begin())
            && vertices[*preds[i].begin()].m_supernode != sn) {
            ++nRule2Split;
        }
    }
    size_t nGated = 0;
    uint64_t cost = 0;
    uint64_t gatedCost = 0;
    size_t nCompared = 0;
    size_t nAlwaysNotify = 0;
    size_t nNotifications = 0;
    for (const PheasantSupernode& sn : supernodes) {
        cost += sn.m_cost;
        for (const PheasantOutput& output : sn.m_outputs) {
            ++(output.m_compared ? nCompared : nAlwaysNotify);
            nNotifications += output.m_consumers.size();
        }
        if (!sn.m_gated) continue;
        ++nGated;
        gatedCost += sn.m_cost;
    }
    V3Stats::addStat("Pheasant, supernodes, gated", nGated);
    V3Stats::addStat("Pheasant, supernodes, ungated", supernodes.size() - nGated);
    V3Stats::addStat("Pheasant, cost, total", cost);
    V3Stats::addStat("Pheasant, cost, gated", gatedCost);
    uint64_t gatedClockedCost = 0;
    for (const PheasantVertex& vtx : vertices) {
        if (supernodes[vtx.m_supernode].m_gated && !vtx.m_logicp->comb()) {
            gatedClockedCost += vtx.m_cost;
        }
    }
    V3Stats::addStat("Pheasant, cost, gated, clocked", gatedClockedCost);
    for (const auto& reasonCost : ungatedCost) {
        V3Stats::addStat("Pheasant, cost, ungated, " + reasonCost.first, reasonCost.second);
    }
    V3Stats::addStat("Pheasant, outputs to gated, compared", nCompared);
    V3Stats::addStat("Pheasant, outputs to gated, always notify", nAlwaysNotify);
    V3Stats::addStat("Pheasant, notifications", nNotifications);
    V3Stats::addStat("Pheasant, GSIM rule 1 pairs split", nRule1Split);
    V3Stats::addStat("Pheasant, GSIM rule 2 pairs split", nRule2Split);
}

}  // namespace

//######################################################################

V3Order::PheasantCtx
V3Order::pheasantCtx(const std::vector<const V3Sched::ProcessList*>& regionLogic,
                     const std::vector<const V3Sched::ProcessList*>& otherLogic) {
    // Everything outside the region writes 'externally': the logic of the other regions, held in
    // 'otherLogic', and all functions in the netlist, except those that only the region's logic
    // or code running before or after the evaluation loop call. The region's processes are not
    // linked into the netlist, so are not visited by scanning it.
    AstNetlist* const netlistp = v3Global.rootp();
    using Opts = OrderPheasantAccessVisitor::Options;
    PheasantCtx ctx;
    VarScopeSet reads;
    WriteMap unused;
    // Functions called by the region's logic, or by code running before or after the evaluation
    // loop, while initial state is set up (all clean flags start dirty) or after it ends.
    // Coroutines resume during evaluation, so are not followed.
    std::unordered_set<const AstCFunc*> internal;
    const Opts collectInternal{true, false, &internal};
    for (const V3Sched::ProcessList* const procListp : regionLogic) {
        for (const V3Sched::Process& process : *procListp) {
            OrderPheasantAccessVisitor::apply(process.m_procp, reads, unused, collectInternal);
        }
    }
    std::unordered_set<const AstCFunc*> outsideLoop;
    for (const VEval eval : {VEval::STATIC, VEval::INITIAL, VEval::STL, VEval::FINAL}) {
        if (AstCFunc* const funcp = netlistp->evalFuncp(eval)) {
            outsideLoop.emplace(funcp);
            OrderPheasantAccessVisitor::apply(funcp, reads, unused, collectInternal);
        }
    }
    internal.insert(outsideLoop.begin(), outsideLoop.end());
    // The writes of each process outside the region, also collecting the functions they call
    std::unordered_set<const AstCFunc*> calledOutside;
    std::vector<std::pair<const AstNode*, WriteMap>> externalWrites;
    for (const V3Sched::ProcessList* const procListp : otherLogic) {
        for (const V3Sched::Process& process : *procListp) {
            WriteMap writes;
            OrderPheasantAccessVisitor::apply(process.m_procp, reads, writes,
                                              {true, true, &calledOutside});
            externalWrites.emplace_back(process.m_procp, std::move(writes));
        }
    }
    // Functions called from any other function are outside too, until no more are found
    std::vector<AstCFunc*> funcps;
    netlistp->foreach([&](AstCFunc* funcp) { funcps.push_back(funcp); });
    while (true) {
        std::unordered_set<const AstCFunc*> called;
        for (AstCFunc* const funcp : funcps) {
            if (!internal.count(funcp)) {
                OrderPheasantAccessVisitor::apply(funcp, reads, unused, {false, true, &called});
            }
        }
        called.insert(calledOutside.begin(), calledOutside.end());
        bool changed = false;
        for (const AstCFunc* const funcp : called) {
            if (!outsideLoop.count(funcp) && internal.erase(funcp)) changed = true;
        }
        if (!changed) break;
    }
    // The writes of the functions outside, without following calls, as each is scanned
    for (AstCFunc* const funcp : funcps) {
        if (internal.count(funcp)) continue;
        WriteMap writes;
        OrderPheasantAccessVisitor::apply(funcp, reads, writes, {false, true, nullptr});
        externalWrites.emplace_back(funcp, std::move(writes));
    }
    for (const auto& procWrites : externalWrites) {
        for (const auto& vscpParts : procWrites.second)
            ctx.m_externalWrites.emplace(vscpParts.first);
    }
    // Externally written variable -> the processes in the region writing it
    std::unordered_map<const AstVarScope*, std::vector<const AstNode*>> regionWriters;
    for (const V3Sched::ProcessList* const procListp : regionLogic) {
        for (const V3Sched::Process& process : *procListp) {
            WriteMap writes;
            OrderPheasantAccessVisitor::apply(process.m_procp, reads, writes);
            for (const auto& vscpParts : writes) {
                if (ctx.m_externalWrites.count(vscpParts.first)) {
                    regionWriters[vscpParts.first].push_back(process.m_procp);
                }
            }
        }
    }
    size_t nCopies = 0;
    for (const auto& procWrites : externalWrites) {
        // A copy of region logic made by replication writes what the original does, so look for
        // the original among the writers of any one of its variables
        bool isCopy = false;
        if (!VN_IS(procWrites.first, CFunc)) {
            for (const auto& vscpParts : procWrites.second) {
                const auto it = regionWriters.find(vscpParts.first);
                if (it == regionWriters.end()) continue;
                isCopy
                    = std::any_of(it->second.begin(), it->second.end(), [&](const AstNode* procp) {
                          return procp->sameTree(procWrites.first);
                      });
                break;
            }
        }
        if (isCopy) {
            ++nCopies;
            continue;
        }
        for (const auto& vscpParts : procWrites.second) {
            Parts& parts = ctx.m_externalWriteParts[vscpParts.first];
            parts.insert(parts.end(), vscpParts.second.begin(), vscpParts.second.end());
        }
    }
    V3Stats::addStat("Pheasant, externally written variables", ctx.m_externalWrites.size());
    V3Stats::addStat("Pheasant, external processes copying region logic", nCopies);
    V3Stats::addStat("Pheasant, functions called only by the region or outside the loop",
                     internal.size());
    return ctx;
}

AstNodeStmt* V3Order::createSerialPheasant(OrderMoveGraph& moveGraph, const std::string& tag,
                                           bool slow, const PheasantCtx& ctx) {
    // One MTask per logic vertex, dependencies through variables made direct where cheap. The
    // other variable vertices stay as MTasks without logic, as removing them could add a
    // quadratic number of edges; grouping treats them as members of no size.
    const std::unique_ptr<OrderMTaskGraph> graphp = OrderMTaskGraph::build(moveGraph);

    // Analyse the logic, before emitting moves the statements out of it
    std::vector<PheasantVertex> vertices;
    std::unordered_map<const OrderLogicVertex*, size_t> logicToVertex;
    std::unordered_map<const LogicMTask*, PheasantGroup> groups;
    std::map<std::string, uint64_t> ungatedCost;  // Reason -> cost of logic not gated
    for (V3GraphVertex& vtx : graphp->vertices()) {
        LogicMTask* const mtaskp = vtx.as<LogicMTask>();
        if (mtaskp == graphp->entryp() || mtaskp == graphp->exitp()) continue;
        PheasantGroup& group = groups[mtaskp];
        group = {nullptr, true};
        for (const OrderMoveVertex& mVtx : mtaskp->vertexList()) {
            const OrderDomain* const domainp = mVtx.domScope().domainp();
            if (group.m_domainp && group.m_domainp != domainp) group.m_gated = false;
            group.m_domainp = domainp;
            const OrderLogicVertex* const logicp = mVtx.logicp();
            if (!logicp) continue;
            PheasantVertex pVtx{logicp, {},     {},
                                true,   mtaskp, V3InstrCount::count(logicp->nodep(), false)};
            const bool skippable
                = OrderPheasantAccessVisitor::apply(logicp->nodep(), pVtx.m_reads, pVtx.m_writes);
            if (const char* const whyNotp = ungatedReason(logicp, skippable, pVtx.m_reads, ctx)) {
                ungatedCost[whyNotp] += pVtx.m_cost;
                group.m_gated = false;
                pVtx.m_gateable = false;
            }
            logicToVertex.emplace(logicp, vertices.size());
            vertices.push_back(std::move(pVtx));
        }
    }
    ungateSharedClocked(vertices, groups, ungatedCost, ctx);
    checkSoleWriters(vertices, ctx);

    const std::vector<LogicMTask*> partitionOrder = PheasantGrouper::apply(*graphp, groups);

    // Emission order. Each change of domain starts a new function under a separate trigger
    // check, so stay on one domain as long as dependencies allow, in the partitioned order
    // within it. With -fpheasant-graphstream, plain MTask id order instead, for comparison.
    std::unordered_map<const V3GraphVertex*, std::pair<const OrderDomain*, size_t>> keys;
    for (size_t i = 0; i < partitionOrder.size(); ++i) {
        LogicMTask* const mtaskp = partitionOrder[i];
        const auto it = groups.find(mtaskp);
        if (it != groups.end()) {
            keys.emplace(mtaskp, std::make_pair(it->second.m_domainp, i));
        } else if (mtaskp == graphp->entryp() || mtaskp == graphp->exitp()) {
            keys.emplace(mtaskp, std::make_pair(nullptr, i));
        }
    }
    struct EmitLessThan final {
        const std::unordered_map<const V3GraphVertex*, std::pair<const OrderDomain*, size_t>>&
            m_keys;
        const bool m_byId;
        bool operator()(const V3GraphVertex* ap, const V3GraphVertex* bp) const {
            if (m_byId) return ap->as<LogicMTask>()->id() < bp->as<LogicMTask>()->id();
            const auto& a = m_keys.at(ap);
            const auto& b = m_keys.at(bp);
            // Domains are interned, so distinct pointers have distinct (ordered) triggers
            if (a.first != b.first) return !a.first || (b.first && *a.first < *b.first);
            return a.second < b.second;
        }
    };
    std::vector<LogicMTask*> order;
    GraphStream<EmitLessThan> stream{graphp.get(), GraphWay::FORWARD,
                                     EmitLessThan{keys, v3Global.opt.fPheasantGraphStream()}};
    while (const V3GraphVertex* const vtxp = stream.nextp()) {
        order.push_back(const_cast<LogicMTask*>(vtxp->as<LogicMTask>()));
    }

    // Emit each MTask contiguously, in 'order', as V3OrderParallel does
    moveGraph.userClearVertices();
    for (V3GraphVertex& vtx : graphp->vertices()) {
        LogicMTask* const mtaskp = vtx.as<LogicMTask>();
        while (OrderMoveVertex* const mVtxp = mtaskp->vertexList().unlinkFront()) {
            mVtxp->userp(mtaskp);
        }
    }
    for (V3GraphVertex* const vtxp : moveGraph.vertices().unlinkable()) {
        OrderMoveVertex* const mVtxp = vtxp->as<OrderMoveVertex>();
        if (mVtxp->userp()) continue;
        UASSERT_OBJ(!mVtxp->logicp(), mVtxp, "Logic OrderMoveVertex not assigned to MTask");
        mVtxp->rerouteEdges(&moveGraph);
        VL_DO_DANGLING(mVtxp->unlinkDelete(&moveGraph), mVtxp);
    }
    for (V3GraphVertex& vtx : moveGraph.vertices()) {
        OrderMoveVertex* const mVtxp = vtx.as<OrderMoveVertex>();
        LogicMTask* const mtaskp = static_cast<LogicMTask*>(mVtxp->userp());
        mtaskp->vertexList().linkBack(mVtxp);
        for (V3GraphEdge* const edgep : mVtxp->outEdges().unlinkable()) {
            if (edgep->top()->userp() != mtaskp) VL_DO_DANGLING(edgep->unlinkDelete(), edgep);
        }
    }

    // The supernodes, in emission order: the MTasks with logic
    std::vector<PheasantSupernode> supernodes;
    std::unordered_map<const LogicMTask*, size_t> mtaskSupernode;
    for (LogicMTask* const mtaskp : order) {
        const auto it = groups.find(mtaskp);  // Skip entry and exit
        if (it == groups.end()) continue;
        bool hasLogic = false;
        for (const OrderMoveVertex& mVtx : mtaskp->vertexList()) {
            if (const OrderLogicVertex* const logicp = mVtx.logicp()) {
                vertices[logicToVertex.at(logicp)].m_supernode = supernodes.size();
                hasLogic = true;
            }
        }
        if (!hasLogic) continue;
        const bool gated
            = it->second.m_gated
              && mtaskp->cost() >= static_cast<uint32_t>(v3Global.opt.pheasantMinGateCost());
        if (it->second.m_gated && !gated) ungatedCost["small"] += mtaskp->cost();
        mtaskSupernode.emplace(mtaskp, supernodes.size());
        supernodes.push_back({gated, mtaskp->cost()});
    }
    const size_t nFlags = addFlagsAndOutputs(supernodes, vertices);
    addCommitGates(supernodes, vertices, ctx);
    AstVarScope* flagsVscp = nullptr;
    AstVarScope* ranVscp = nullptr;
    if (nFlags) {
        AstNetlist* const netlistp = v3Global.rootp();
        FileLine* const flp = netlistp->topScopep()->fileline();
        AstNodeDType* const bitDTypep = netlistp->findBitDType(1, 1, VSigning::UNSIGNED);
        AstRange* const rangep = new AstRange{flp, static_cast<int>(nFlags - 1), 0};
        AstNodeDType* const dtypep = new AstUnpackArrayDType{flp, bitDTypep, rangep};
        netlistp->typeTablep()->addTypesp(dtypep);
        // A temporary, so zeroed (dirty) on construction
        flagsVscp = netlistp->topScopep()->createTemp("__V" + tag + "PheasantClean", dtypep);
        const bool ranUsed = std::any_of(supernodes.begin(), supernodes.end(),
                                         [](const PheasantSupernode& sn) { return sn.m_ranUsed; });
        if (ranUsed) {
            ranVscp = netlistp->topScopep()->createTemp("__V" + tag + "PheasantRan", dtypep);
        }
    }

    OrderMoveGraphSerializer serializer{moveGraph};
    V3OrderCFuncEmitter emitter{moveGraph.orderGraph().trigVscp(), tag, slow};
    PheasantEmitter pheasantEmitter{emitter, flagsVscp, ranVscp};
    OrderMoveDomScope* prevDomScopep = nullptr;
    for (LogicMTask* const mtaskp : order) {
        const auto it = mtaskSupernode.find(mtaskp);
        const PheasantSupernode* const snp
            = it != mtaskSupernode.end() ? &supernodes[it->second] : nullptr;
        const bool needsCode = snp && PheasantEmitter::needsCode(*snp);
        bool begun = false;
        std::vector<AstVarScope*> olds;
        while (OrderMoveVertex* const mVtxp = mtaskp->vertexList().unlinkFront()) {
            if (mVtxp->inEmpty()) serializer.addSeed(mVtxp);
        }
        while (OrderMoveVertex* const mVtxp = serializer.getNext()) {
            if (OrderLogicVertex* const logicp = mVtxp->logicp()) {
                if (!begun) {
                    // Outside a supernode, a new function for each scope, for better combining
                    OrderMoveDomScope* const domScopep = &mVtxp->domScope();
                    if (domScopep != prevDomScopep) emitter.forceNewFunction();
                    prevDomScopep = domScopep;
                }
                if (needsCode && !begun) {
                    olds = pheasantEmitter.begin(*snp, logicp);
                    begun = true;
                }
                emitter.emitLogic(logicp);
            }
            VL_DO_DANGLING(mVtxp->unlinkDelete(&moveGraph), mVtxp);
        }
        if (begun) pheasantEmitter.end(*snp, olds);
    }

    // Delete the remaining variable vertices
    for (V3GraphVertex* const vtxp : moveGraph.vertices().unlinkable()) {
        UASSERT_OBJ(!vtxp->as<OrderMoveVertex>()->logicp(), vtxp, "Logic vertex not emitted");
        VL_DO_DANGLING(vtxp->unlinkDelete(&moveGraph), vtxp);
    }

    if (v3Global.opt.stats()) addStats(supernodes, vertices, ungatedCost);
    return emitter.getStmts();
}
