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
// them on a change. Writes from outside the region are not tracked, so logic
// reading a variable written there (PheasantCtx) is never gated. Logic with
// effects beyond the variables it writes is never gated either.
//
// Skipping logic leaves what it writes unchanged, so gated logic must be the
// sole writer of its targets: other writers of a combinational target are an
// error, and clocked logic sharing its targets is not gated. A commit
// (AlwaysPost) of clocked logic only runs if logic it commits ran.
//
// Supernodes are built on an OrderMTaskGraph of the region, starting with
// one MTask per logic vertex, with Kernighan's optimal sequential
// partitioning: taking a topological order that keeps chains together, each
// maximal run of gated MTasks of one domain is cut into contiguous segments
// of at most --pheasant-partition-size static cost, with the fewest
// dependencies between segments, and each segment becomes a supernode. A
// contiguous segment of a topological order is convex, so this keeps the
// graph acyclic, and each supernode can be emitted contiguously. Supernodes
// below --pheasant-min-gate-cost are not gated.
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

    bool isPre() const { return VN_IS(m_logicp->nodep(), AlwaysPre); }
    bool isPost() const { return VN_IS(m_logicp->nodep(), AlwaysPost); }
    bool writes(const AstVarScope* vscp) const {
        return m_writes.count(const_cast<AstVarScope*>(vscp));
    }
};

// The vertices reading and writing each variable, by index
class PheasantAccessors final {
    std::unordered_map<const AstVarScope*, std::vector<size_t>> m_readers;
    std::unordered_map<const AstVarScope*, std::vector<size_t>> m_writers;
    const std::vector<size_t> m_none;

    const std::vector<size_t>&
    find(const std::unordered_map<const AstVarScope*, std::vector<size_t>>& map,
         const AstVarScope* vscp) const {
        const auto it = map.find(vscp);
        return it == map.end() ? m_none : it->second;
    }

public:
    explicit PheasantAccessors(const std::vector<PheasantVertex>& vertices) {
        for (size_t i = 0; i < vertices.size(); ++i) {
            for (const AstVarScope* const vscp : vertices[i].m_reads) m_readers[vscp].push_back(i);
            for (const auto& vscpParts : vertices[i].m_writes) {
                m_writers[vscpParts.first].push_back(i);
            }
        }
    }
    const std::vector<size_t>& readers(const AstVarScope* vscp) const {
        return find(m_readers, vscp);
    }
    const std::vector<size_t>& writers(const AstVarScope* vscp) const {
        return find(m_writers, vscp);
    }
};

// What the grouping needs to know of an MTask
struct PheasantGroup final {
    const OrderDomain* m_domainp;  // Sensitivity domain of all its logic
    bool m_gated;  // All its logic can be gated
};

// A variable written by a supernode and read by gated supernodes
struct PheasantOutput final {
    AstVarScope* m_vscp;  // The variable
    bool m_compared;  // Notify only on a change, otherwise on every run
    std::vector<int> m_consumers;  // Flags of the gated supernodes reading it
};

// A supernode, in emission order
struct PheasantSupernode final {
    bool m_gated;  // Skipped while clean
    uint64_t m_cost;  // Static cost of its logic
    int m_flag = -1;  // Index of its flags, if gated
    bool m_ranUsed = false;  // Records whether it ran, for commits gated on that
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
void ungateSharedClocked(std::vector<PheasantVertex>& vertices, const PheasantAccessors& accessors,
                         std::unordered_map<const LogicMTask*, PheasantGroup>& groups,
                         std::map<std::string, uint64_t>& ungatedCost,
                         const V3Order::PheasantCtx& ctx) {
    for (size_t b = 0; b < vertices.size(); ++b) {
        PheasantVertex& body = vertices[b];
        if (!body.m_gateable || body.m_logicp->comb()) continue;
        const auto onlyBodyWrites = [&](const AstVarScope* vscp) {
            const std::vector<size_t>& writers = accessors.writers(vscp);
            return std::all_of(writers.begin(), writers.end(), [&](size_t w) {
                return w == b || vertices[w].isPre() || vertices[w].isPost();
            });
        };
        const auto commitsOnlyBody = [&](const PheasantVertex& post) {
            return std::all_of(post.m_reads.begin(), post.m_reads.end(),
                               [&](const AstVarScope* vscp) {
                                   return post.writes(vscp) || onlyBodyWrites(vscp);
                               });
        };
        const auto soleWriter = [&](const AstVarScope* vscp) {
            const std::vector<size_t>& writers = accessors.writers(vscp);
            return !isExternallyWritten(vscp, ctx)
                   && std::all_of(writers.begin(), writers.end(), [&](size_t w) {
                          return w == b || (vertices[w].isPost() && commitsOnlyBody(vertices[w]));
                      });
        };
        const auto soleTarget = [&](const std::pair<AstVarScope* const, Parts>& vscpParts) {
            const AstVarScope* const targetp = vscpParts.first;
            if (targetp->varp()->isFuncLocal()) return true;
            if (isExternallyWritten(targetp, ctx) || !onlyBodyWrites(targetp)) return false;
            for (const size_t p : accessors.readers(targetp)) {
                if (!vertices[p].isPost()) continue;
                for (const auto& committed : vertices[p].m_writes) {
                    if (!soleWriter(committed.first)) return false;
                }
            }
            return true;
        };
        if (std::all_of(body.m_writes.begin(), body.m_writes.end(), soleTarget)) continue;
        body.m_gateable = false;
        groups.at(body.m_mtaskp).m_gated = false;
        ungatedCost["clocked, shared target"] += body.m_cost;
    }
}

// Skipping gateable combinational logic leaves the variables it writes unchanged, which is only
// correct if nothing else writes the same parts of them. Such multiple drivers are not supported.
void checkSoleWriters(const std::vector<PheasantVertex>& vertices,
                      const PheasantAccessors& accessors, const V3Order::PheasantCtx& ctx) {
    const auto gateableComb
        = [](const PheasantVertex& vtx) { return vtx.m_gateable && vtx.m_logicp->comb(); };
    // Function locals are temporaries of each call, not state shared between writers
    std::vector<const AstVarScope*> vars;
    std::unordered_set<const AstVarScope*> seen;
    for (const PheasantVertex& vtx : vertices) {
        if (!gateableComb(vtx)) continue;
        for (const auto& vscpParts : vtx.m_writes) {
            const AstVarScope* const vscp = vscpParts.first;
            if (!vscp->varp()->isFuncLocal() && seen.emplace(vscp).second) vars.push_back(vscp);
        }
    }
    // A part written, and its writer if gateable combinational logic
    struct Part final {
        std::pair<uint32_t, uint32_t> m_bits;
        const PheasantVertex* m_gateablep;
        bool operator<(const Part& other) const { return m_bits < other.m_bits; }
    };
    for (const AstVarScope* const vscp : vars) {
        std::vector<Part> parts;
        const auto addParts = [&](Parts writerParts, const PheasantVertex* gateablep) {
            // Merge the overlapping parts of one writer
            std::sort(writerParts.begin(), writerParts.end());
            const size_t first = parts.size();
            for (const auto& bits : writerParts) {
                if (parts.size() > first && bits.first <= parts.back().m_bits.second) {
                    parts.back().m_bits.second = std::max(parts.back().m_bits.second, bits.second);
                } else {
                    parts.push_back({bits, gateablep});
                }
            }
        };
        for (const size_t w : accessors.writers(vscp)) {
            const PheasantVertex& vtx = vertices[w];
            addParts(vtx.m_writes.at(const_cast<AstVarScope*>(vscp)),
                     gateableComb(vtx) ? &vtx : nullptr);
        }
        const auto it = ctx.m_externalWriteParts.find(vscp);
        if (it != ctx.m_externalWriteParts.end()) addParts(it->second, nullptr);
        // The parts of one writer are disjoint, so a part starting before the end of an earlier
        // part overlaps a part of another writer
        std::sort(parts.begin(), parts.end());
        int64_t maxHi = -1;  // Highest end of earlier parts
        const Part* maxGateablep = nullptr;  // Earlier part of gateable logic ending highest
        for (const Part& part : parts) {
            const PheasantVertex* const overlappingp
                = part.m_gateablep && maxHi >= part.m_bits.first ? part.m_gateablep
                  : maxGateablep && maxGateablep->m_bits.second >= part.m_bits.first
                      ? maxGateablep->m_gateablep
                      : nullptr;
            if (overlappingp) {
                overlappingp->m_logicp->nodep()->v3error(
                    "Unsupported: -fpheasant with a variable written by combinational logic "
                    "and also by other logic: "
                    << vscp->varp()->prettyNameQ());
                break;
            }
            maxHi = std::max<int64_t>(maxHi, part.m_bits.second);
            if (part.m_gateablep
                && (!maxGateablep || part.m_bits.second > maxGateablep->m_bits.second)) {
                maxGateablep = &part;
            }
        }
    }
}

//######################################################################
// Merge gated MTasks by sequential partitioning

class PheasantGrouper final {
    OrderMTaskGraph& m_graph;  // The graph being grouped
    std::unordered_map<const LogicMTask*, PheasantGroup>& m_groups;  // Group of each MTask
    const uint64_t m_maxCost = v3Global.opt.pheasantPartitionSize();  // Most cost per supernode
    size_t m_nMerges = 0;
    std::vector<LogicMTask*> m_order;  // The topological order partitioned

    bool isLogic(const LogicMTask* mtaskp) const {
        return mtaskp != m_graph.entryp() && mtaskp != m_graph.exitp();
    }
    // A topological order that keeps chains together: Kahn's algorithm, continuing with a
    // successor of the last ordered MTask whenever one is ready
    std::vector<LogicMTask*> depthFirstOrder() {
        std::unordered_map<const LogicMTask*, size_t> nPending;
        std::vector<LogicMTask*> stack;
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            LogicMTask* const mtaskp = vtx.as<LogicMTask>();
            nPending.emplace(mtaskp, mtaskp->inEdges().size());
            if (mtaskp->inEmpty()) stack.push_back(mtaskp);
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
        for (size_t j = n; j > 0; j = start[j]) {
            for (size_t i = start[j] + 1; i < j; ++i) {
                m_groups.erase(run[i]);
                m_graph.mergeMTasks(run[start[j]], run[i]);
                m_order[runEnd - n + i] = nullptr;
                ++m_nMerges;
            }
        }
    }

    // Partition each maximal run of gated MTasks of one domain in a topological order
    void partitionSequentially() {
        std::vector<LogicMTask*> run;
        m_order = depthFirstOrder();
        for (size_t pos = 0; pos < m_order.size(); ++pos) {
            LogicMTask* const mtaskp = m_order[pos];
            const bool gated = isLogic(mtaskp) && m_groups.at(mtaskp).m_gated;
            if (!gated
                || (!run.empty()
                    && m_groups.at(mtaskp).m_domainp != m_groups.at(run.back()).m_domainp)) {
                partitionRun(run, pos);
                run.clear();
            }
            if (gated) run.push_back(mtaskp);
        }
        partitionRun(run, m_order.size());
    }

    PheasantGrouper(OrderMTaskGraph& graph,
                    std::unordered_map<const LogicMTask*, PheasantGroup>& groups)
        : m_graph{graph}
        , m_groups{groups} {
        partitionSequentially();
        V3Stats::addStat("Pheasant, merges", m_nMerges);
    }

    // Domain and position in the order partitioned of each MTask
    using Key = std::pair<const OrderDomain*, size_t>;
    struct EmitLessThan final {
        const std::unordered_map<const V3GraphVertex*, Key>& m_keys;
        bool operator()(const V3GraphVertex* ap, const V3GraphVertex* bp) const {
            const Key& a = m_keys.at(ap);
            const Key& b = m_keys.at(bp);
            // Domains are interned, so distinct pointers have distinct (ordered) triggers
            if (a.first != b.first) return !a.first || (b.first && *a.first < *b.first);
            return a.second < b.second;
        }
    };

public:
    // Group the MTasks, removing those merged away from 'groups'. Returns the emission order.
    // Each change of domain starts a new function under a separate trigger check, so it stays on
    // one domain as long as dependencies allow, in the order partitioned within it, in which each
    // supernode is contiguous.
    static std::vector<LogicMTask*>
    apply(OrderMTaskGraph& graph, std::unordered_map<const LogicMTask*, PheasantGroup>& groups) {
        const PheasantGrouper grouper{graph, groups};
        std::unordered_map<const V3GraphVertex*, Key> keys;
        for (size_t i = 0; i < grouper.m_order.size(); ++i) {
            LogicMTask* const mtaskp = grouper.m_order[i];
            if (!mtaskp) continue;  // Merged away
            const auto it = groups.find(mtaskp);  // Entry and exit have no group
            keys.emplace(mtaskp, Key{it == groups.end() ? nullptr : it->second.m_domainp, i});
        }
        std::vector<LogicMTask*> order;
        GraphStream<EmitLessThan> stream{&graph, GraphWay::FORWARD, EmitLessThan{keys}};
        while (const V3GraphVertex* const vtxp = stream.nextp()) {
            order.push_back(const_cast<LogicMTask*>(vtxp->as<LogicMTask>()));
        }
        return order;
    }
};

//######################################################################

// Number the flags of the gated supernodes, and find the outputs of all supernodes
size_t addFlagsAndOutputs(std::vector<PheasantSupernode>& supernodes,
                          const std::vector<PheasantVertex>& vertices,
                          const PheasantAccessors& accessors) {
    size_t nFlags = 0;
    for (PheasantSupernode& sn : supernodes) {
        if (sn.m_gated) sn.m_flag = nFlags++;
    }
    // Supernode -> its outputs -> flags of their consumers
    std::vector<std::map<AstVarScope*, std::set<int>>> outputs(supernodes.size());
    for (const PheasantVertex& vtx : vertices) {
        for (const auto& vscpParts : vtx.m_writes) {
            for (const size_t r : accessors.readers(vscpParts.first)) {
                const PheasantVertex& reader = vertices[r];
                const int flag = supernodes[reader.m_supernode].m_flag;
                if (flag < 0) continue;
                // A supernode is woken by its own writes only if they are read as state from
                // its previous run: by clocked logic, or by logic writing them too
                const bool carried = !reader.m_logicp->comb() || reader.writes(vscpParts.first);
                if (reader.m_supernode != vtx.m_supernode || carried) {
                    outputs[vtx.m_supernode][vscpParts.first].emplace(flag);
                }
            }
        }
    }
    for (size_t i = 0; i < supernodes.size(); ++i) {
        for (const auto& vscpConsumers : outputs[i]) {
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
                      return std::make_pair(a.m_vscp->scopep()->name(), a.m_vscp->varp()->name())
                             < std::make_pair(b.m_vscp->scopep()->name(),
                                              b.m_vscp->varp()->name());
                  });
    }
    return nFlags;
}

// A commit (AlwaysPost) writes back an unchanged value unless a body writing what it reads ran
// in this evaluation. Gate each supernode of only commits on its bodies having run, so skipped
// bodies also skip their commits, and the compares and notifications of those.
void addCommitGates(std::vector<PheasantSupernode>& supernodes,
                    const std::vector<PheasantVertex>& vertices,
                    const PheasantAccessors& accessors, const V3Order::PheasantCtx& ctx) {
    std::vector<std::set<int>> runIf(supernodes.size());  // Flags of the bodies
    std::vector<bool> commitsOnly(supernodes.size(), true);
    for (const PheasantVertex& vtx : vertices) {
        std::set<int>& bodies = runIf[vtx.m_supernode];
        // The 'ran' record of a body is current only if evaluated with the commit
        const auto addBody = [&](size_t w) {
            const PheasantVertex& writer = vertices[w];
            if (&writer == &vtx || writer.isPre()) return true;
            const int flag = supernodes[writer.m_supernode].m_flag;
            bodies.emplace(flag);
            return flag >= 0 && writer.m_logicp->domainp() == vtx.m_logicp->domainp();
        };
        const auto bodiesOnly = [&](const AstVarScope* vscp) {
            const std::vector<size_t>& writers = accessors.writers(vscp);
            return !isExternallyWritten(vscp, ctx)
                   && std::all_of(writers.begin(), writers.end(), addBody);
        };
        if (!vtx.isPost() || supernodes[vtx.m_supernode].m_gated
            || !std::all_of(vtx.m_reads.begin(), vtx.m_reads.end(), bodiesOnly)) {
            commitsOnly[vtx.m_supernode] = false;
        }
    }
    std::vector<size_t> flagSupernode;
    for (size_t i = 0; i < supernodes.size(); ++i) {
        if (supernodes[i].m_gated) flagSupernode.push_back(i);
    }
    size_t nCommits = 0;
    for (size_t i = 0; i < supernodes.size(); ++i) {
        if (!commitsOnly[i] || runIf[i].empty()) continue;
        ++nCommits;
        supernodes[i].m_runIf.assign(runIf[i].begin(), runIf[i].end());
        for (const int flag : runIf[i]) supernodes[flagSupernode[flag]].m_ranUsed = true;
    }
    V3Stats::addStat("Pheasant, supernodes, gated commits", nCommits);
}

// Emits the logic of the region, gating it by supernode
class PheasantEmitter final {
    V3OrderCFuncEmitter& m_emitter;  // The underlying function emitter
    AstVarScope* const m_cleanp;  // Clean flag of each gated supernode
    AstVarScope* const m_ranp;  // Whether each gated supernode ran, if commits are gated on it
    FileLine* const m_flp = v3Global.rootp()->fileline();
    size_t m_nOlds = 0;  // Old value locals created, for unique names

    AstNodeExpr* flagp(AstVarScope* flagsp, int flag, VAccess access) const {
        return new AstArraySel{m_flp, new AstVarRef{m_flp, flagsp, access}, flag};
    }
    AstNodeStmt* setFlag(AstVarScope* flagsp, int flag, AstNodeExpr* valuep) const {
        return new AstAssign{m_flp, flagp(flagsp, flag, VAccess::WRITE), valuep};
    }
    AstNodeStmt* setClean(int flag, bool clean) const {
        return setFlag(m_cleanp, flag,
                       clean ? new AstConst{m_flp, AstConst::BitTrue{}}
                             : new AstConst{m_flp, AstConst::BitFalse{}});
    }
    AstVarScope* newOld(AstCFunc* funcp, AstNodeDType* dtypep) {
        const std::string name = "__VpheasantOld" + std::to_string(m_nOlds++);
        AstVar* const varp = new AstVar{m_flp, VVarType::BLOCKTEMP, name, dtypep};
        varp->funcLocal(true);
        varp->noReset(true);
        funcp->addVarsp(varp);
        AstVarScope* const vscp = new AstVarScope{m_flp, funcp->scopep(), varp};
        funcp->scopep()->addVarsp(vscp);
        return vscp;
    }

public:
    PheasantEmitter(V3OrderCFuncEmitter& emitter, AstVarScope* cleanp, AstVarScope* ranp)
        : m_emitter{emitter}
        , m_cleanp{cleanp}
        , m_ranp{ranp} {}

    static bool needsCode(const PheasantSupernode& sn) {
        return sn.m_gated || !sn.m_runIf.empty() || !sn.m_outputs.empty();
    }

    // Start 'sn', whose first logic is 'lVtxp'. Returns the old value locals of its outputs.
    std::vector<AstVarScope*> begin(const PheasantSupernode& sn, const OrderLogicVertex* lVtxp) {
        AstNodeExpr* condp = nullptr;
        AstNodeStmt* prep = nullptr;
        if (sn.m_gated) condp = new AstLogNot{m_flp, flagp(m_cleanp, sn.m_flag, VAccess::READ)};
        if (sn.m_ranUsed) {
            prep = setFlag(m_ranp, sn.m_flag, condp);  // ran[k] = !clean[k]; if (ran[k]) ...
            condp = flagp(m_ranp, sn.m_flag, VAccess::READ);
        }
        for (const int flag : sn.m_runIf) {
            AstNodeExpr* const ranp = flagp(m_ranp, flag, VAccess::READ);
            condp = condp ? new AstLogOr{m_flp, condp, ranp} : ranp;
        }
        AstCFunc* const funcp = m_emitter.beginSupernode(lVtxp, condp, prep);
        AstNodeStmt* stmtsp = sn.m_gated ? setClean(sn.m_flag, true) : nullptr;
        std::vector<AstVarScope*> olds;
        for (const PheasantOutput& output : sn.m_outputs) {
            olds.push_back(output.m_compared ? newOld(funcp, output.m_vscp->varp()->dtypep())
                                             : nullptr);
            if (!olds.back()) continue;
            stmtsp = AstNode::addNext(
                stmtsp, new AstAssign{m_flp, new AstVarRef{m_flp, olds.back(), VAccess::WRITE},
                                      new AstVarRef{m_flp, output.m_vscp, VAccess::READ}});
        }
        if (stmtsp) m_emitter.addStmts(stmtsp);
        return olds;
    }

    // Finish 'sn', notifying the consumers of its outputs
    void end(const PheasantSupernode& sn, const std::vector<AstVarScope*>& olds) {
        AstNodeStmt* stmtsp = nullptr;
        for (size_t i = 0; i < sn.m_outputs.size(); ++i) {
            const PheasantOutput& output = sn.m_outputs[i];
            for (const int consumer : output.m_consumers) {
                if (!olds[i]) {
                    stmtsp = AstNode::addNext(stmtsp, setClean(consumer, false));
                    continue;
                }
                // Branchless, as the outcome is hard to predict: clean[c] &= (x == old)
                AstNodeExpr* const cleanp = flagp(m_cleanp, consumer, VAccess::READ);
                AstAnd* const andp = new AstAnd{
                    m_flp, cleanp,
                    new AstEq{m_flp, new AstVarRef{m_flp, output.m_vscp, VAccess::READ},
                              new AstVarRef{m_flp, olds[i], VAccess::READ}}};
                andp->dtypeFrom(cleanp);
                stmtsp = AstNode::addNext(stmtsp, setFlag(m_cleanp, consumer, andp));
            }
        }
        m_emitter.endSupernode(stmtsp);
    }
};

void addStats(const std::vector<PheasantSupernode>& supernodes,
              const std::vector<PheasantVertex>& vertices,
              const std::map<std::string, uint64_t>& ungatedCost) {
    std::map<std::string, uint64_t> stats = {{"supernodes, gated", 0}};
    for (const auto& reasonCost : ungatedCost) {
        stats["cost, ungated, " + reasonCost.first] = reasonCost.second;
    }
    for (const PheasantSupernode& sn : supernodes) {
        stats["cost, total"] += sn.m_cost;
        stats[sn.m_gated ? "supernodes, gated" : "supernodes, ungated"] += 1;
        if (sn.m_gated) stats["cost, gated"] += sn.m_cost;
        for (const PheasantOutput& output : sn.m_outputs) {
            stats[output.m_compared ? "outputs to gated, compared"
                                    : "outputs to gated, always notify"]
                += 1;
            stats["notifications"] += output.m_consumers.size();
        }
    }
    for (const PheasantVertex& vtx : vertices) {
        if (supernodes[vtx.m_supernode].m_gated && !vtx.m_logicp->comb()) {
            stats["cost, gated, clocked"] += vtx.m_cost;
        }
    }
    for (const auto& nameValue : stats) {
        V3Stats::addStat("Pheasant, " + nameValue.first, nameValue.second);
    }
}

}  // namespace

//######################################################################

V3Order::PheasantCtx
V3Order::pheasantCtx(const std::vector<const V3Sched::ProcessList*>& regionLogic,
                     const std::vector<const V3Sched::ProcessList*>& otherLogic) {
    // Everything outside the region writes 'externally': the logic of the other regions, and all
    // functions in the netlist, except those only called by the region's logic, or by code
    // running before or after the evaluation loop. The region's processes are not linked into
    // the netlist, so are not visited by scanning it.
    AstNetlist* const netlistp = v3Global.rootp();
    using Visitor = OrderPheasantAccessVisitor;
    PheasantCtx ctx;
    VarScopeSet reads;
    WriteMap unused;
    // Functions called by the region's logic, or by code running before or after the evaluation
    // loop, while initial state is set up (all clean flags start dirty) or after it ends.
    // Coroutines resume during evaluation, so are not followed.
    std::unordered_set<const AstCFunc*> internal;
    const Visitor::Options collectInternal{true, false, &internal};
    for (const V3Sched::ProcessList* const procListp : regionLogic) {
        for (const V3Sched::Process& process : *procListp) {
            Visitor::apply(process.m_procp, reads, unused, collectInternal);
        }
    }
    std::unordered_set<const AstCFunc*> outsideLoop;
    for (const VEval eval : {VEval::STATIC, VEval::INITIAL, VEval::STL, VEval::FINAL}) {
        if (AstCFunc* const funcp = netlistp->evalFuncp(eval)) {
            outsideLoop.emplace(funcp);
            Visitor::apply(funcp, reads, unused, collectInternal);
        }
    }
    internal.insert(outsideLoop.begin(), outsideLoop.end());
    // The writes of each process outside the region and each function, without following calls
    std::vector<std::pair<const AstNode*, WriteMap>> externalWrites;
    std::unordered_set<const AstCFunc*> calledOutside;
    for (const V3Sched::ProcessList* const procListp : otherLogic) {
        for (const V3Sched::Process& process : *procListp) {
            externalWrites.emplace_back(process.m_procp, WriteMap{});
            Visitor::apply(process.m_procp, reads, externalWrites.back().second,
                           {false, true, &calledOutside});
        }
    }
    std::unordered_map<const AstCFunc*, std::pair<WriteMap, std::unordered_set<const AstCFunc*>>>
        funcs;  // Function -> its writes, and the functions it calls
    netlistp->foreach([&](AstCFunc* funcp) {
        auto& writesCallees = funcs[funcp];
        Visitor::apply(funcp, reads, writesCallees.first, {false, true, &writesCallees.second});
    });
    // Functions called from outside, directly or indirectly, are outside
    std::vector<const AstCFunc*> outside;
    const auto calledFromOutside = [&](const AstCFunc* funcp) {
        if (!outsideLoop.count(funcp) && internal.erase(funcp)) outside.push_back(funcp);
    };
    for (const auto& funcWrites : funcs) {
        if (!internal.count(funcWrites.first)) outside.push_back(funcWrites.first);
    }
    for (const AstCFunc* const funcp : calledOutside) calledFromOutside(funcp);
    while (!outside.empty()) {
        const AstCFunc* const funcp = outside.back();
        outside.pop_back();
        for (const AstCFunc* const calleep : funcs.at(funcp).second) calledFromOutside(calleep);
    }
    for (auto& funcWrites : funcs) {
        if (internal.count(funcWrites.first)) continue;
        externalWrites.emplace_back(funcWrites.first, std::move(funcWrites.second.first));
    }
    for (const auto& procWrites : externalWrites) {
        for (const auto& vscpParts : procWrites.second) {
            ctx.m_externalWrites.emplace(vscpParts.first);
        }
    }
    // Externally written variable -> the processes in the region writing it
    std::unordered_map<const AstVarScope*, std::vector<const AstNode*>> regionWriters;
    for (const V3Sched::ProcessList* const procListp : regionLogic) {
        for (const V3Sched::Process& process : *procListp) {
            WriteMap writes;
            Visitor::apply(process.m_procp, reads, writes);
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
        const auto writtenp
            = std::find_if(procWrites.second.begin(), procWrites.second.end(),
                           [&](const std::pair<AstVarScope* const, Parts>& vscpParts) {
                               return regionWriters.count(vscpParts.first);
                           });
        if (!VN_IS(procWrites.first, CFunc) && writtenp != procWrites.second.end()) {
            const std::vector<const AstNode*>& originals = regionWriters.at(writtenp->first);
            if (std::any_of(originals.begin(), originals.end(), [&](const AstNode* procp) {
                    return procp->sameTree(procWrites.first);
                })) {
                ++nCopies;
                continue;
            }
        }
        for (const auto& vscpParts : procWrites.second) {
            Parts& parts = ctx.m_externalWriteParts[vscpParts.first];
            parts.insert(parts.end(), vscpParts.second.begin(), vscpParts.second.end());
        }
    }
    V3Stats::addStat("Pheasant, externally written variables", ctx.m_externalWrites.size());
    V3Stats::addStat("Pheasant, external processes copying region logic", nCopies);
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
    const PheasantAccessors accessors{vertices};
    ungateSharedClocked(vertices, accessors, groups, ungatedCost, ctx);
    checkSoleWriters(vertices, accessors, ctx);

    const std::vector<LogicMTask*> order = PheasantGrouper::apply(*graphp, groups);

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
    const size_t nFlags = addFlagsAndOutputs(supernodes, vertices, accessors);
    addCommitGates(supernodes, vertices, accessors, ctx);
    AstVarScope* cleanp = nullptr;
    AstVarScope* ranp = nullptr;
    if (nFlags) {
        AstNetlist* const netlistp = v3Global.rootp();
        FileLine* const flp = netlistp->fileline();
        AstNodeDType* const dtypep = new AstUnpackArrayDType{
            flp, netlistp->findBitDType(), new AstRange{flp, static_cast<int>(nFlags - 1), 0}};
        netlistp->typeTablep()->addTypesp(dtypep);
        // Temporaries, so zeroed (dirty) on construction
        cleanp = netlistp->topScopep()->createTemp("__V" + tag + "PheasantClean", dtypep);
        if (std::any_of(supernodes.begin(), supernodes.end(),
                        [](const PheasantSupernode& sn) { return sn.m_ranUsed; })) {
            ranp = netlistp->topScopep()->createTemp("__V" + tag + "PheasantRan", dtypep);
        }
    }

    // Emit each MTask contiguously, in 'order', as V3OrderParallel does
    linkMoveVertices(moveGraph, *graphp);
    OrderMoveGraphSerializer serializer{moveGraph};
    V3OrderCFuncEmitter emitter{moveGraph.orderGraph().trigVscp(), tag, slow};
    PheasantEmitter pheasantEmitter{emitter, cleanp, ranp};
    OrderMoveDomScope* prevDomScopep = nullptr;
    for (LogicMTask* const mtaskp : order) {
        const auto it = mtaskSupernode.find(mtaskp);
        const PheasantSupernode* const snp
            = it != mtaskSupernode.end() ? &supernodes[it->second] : nullptr;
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
                    if (snp && PheasantEmitter::needsCode(*snp)) {
                        olds = pheasantEmitter.begin(*snp, logicp);
                        begun = true;
                    }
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
