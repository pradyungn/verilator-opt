// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Share code common to instances of a module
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
// V3InstShare's Transformations:
//
//      Scheduling places the logic of each instance of a (not inlined) module
//      into its own CFuncs ('..._sequent__TOP__<scope>__N'), split and ordered
//      differently per instance, so V3Combine finds no identical functions,
//      even though most statements are identical: after V3Descope they refer
//      to the module's variables relative to 'vlSelf'.
//
//      For each module, find runs of consecutive top level statements that
//      occur more than once in its loose CFuncs, move one copy into a new
//      shared CFunc, and replace every occurrence by a call to it with the
//      caller's 'vlSelf'. Call sites stay where the statements were, so the
//      order of evaluation does not change. Then do the same for the branches
//      of the 'if' statements that were not shared (one inner assignment that
//      differs per instance makes a whole 'if' differ), down to MAX_DEPTH.
//      A run needs two copies in hot (not slow) functions; a single hot copy
//      is left in place (sharing it with cold copies would only add a call
//      on the hot path).
//
//      Statements are compared structurally. Module variables and called
//      functions must be the same node via the same self pointer. Function
//      local variables may differ, if they correspond one to one and have
//      similar types. Locals referenced only in the run move into the shared
//      function; locals also referenced elsewhere in their function (in any
//      copy) become reference arguments, and each call passes its own.
//      Arguments cost: a local passed by reference lives in memory and, since
//      references may alias, the shared code reloads and stores it around
//      every write. Each counts against the run's saving, and a run with more
//      than MAX_ARGS is not shared (a shorter run with fewer may be).
//
//      Calls split hot code, so registers do not carry values across them.
//      Sharing pays only when the design's hot code (nodes in functions that
//      are not slow) is large enough that the smaller code relieves
//      instruction cache pressure: below --inst-share-min-size nothing is
//      shared.
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3InstShare.h"

#include "V3Stats.h"

#include <algorithm>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

// Minimum size of a shared run (nodes); smaller runs are not worth a call
constexpr int MIN_RUN_NODES = 40;
// Approximate cost of a call, in nodes
constexpr int CALL_NODES = 8;
// Approximate cost of passing one local by reference, in nodes per call
constexpr int ARG_NODES = 4;
// Most locals passed by reference to one shared function. Such a local lives in
// memory in the callers, and since references may alias each other and the
// module's variables, the shared code reloads and stores them around every write.
constexpr size_t MAX_ARGS = 8;
// Limit on the candidate positions examined per statement
constexpr size_t MAX_CANDIDATES = 64;
// Levels of nested 'if' branches searched below the function bodies
constexpr int MAX_DEPTH = 8;

bool isLocal(const AstVar* varp) { return varp->isFuncLocal(); }

//######################################################################
// Structural comparison with one to one renaming of function locals

class StmtMatcher final {
    std::unordered_map<const AstVar*, const AstVar*> m_fwd;  // Local in a -> local in b
    std::unordered_map<const AstVar*, const AstVar*> m_bwd;  // Local in b -> local in a

    bool sameVar(const AstVar* ap, const AstVar* bp) {
        if (isLocal(ap) != isLocal(bp)) return false;
        if (!isLocal(ap)) return ap == bp;
        const auto fit = m_fwd.find(ap);
        const auto bit = m_bwd.find(bp);
        if (fit != m_fwd.end() || bit != m_bwd.end()) {
            return fit != m_fwd.end() && bit != m_bwd.end() && fit->second == bp
                   && bit->second == ap;
        }
        if (!ap->dtypep()->similarDType(bp->dtypep())) return false;
        if (ap->lifetime().isStatic() || bp->lifetime().isStatic() || ap->valuep()
            || bp->valuep()) {
            return false;
        }
        m_fwd.emplace(ap, bp);
        m_bwd.emplace(bp, ap);
        return true;
    }
    bool sameNode(const AstNode* ap, const AstNode* bp) {
        if (ap->type() != bp->type()) return false;
        if (!ap->dtypep() != !bp->dtypep()) return false;
        if (ap->dtypep() && !ap->dtypep()->similarDType(bp->dtypep())) return false;
        if (const AstNodeVarRef* const arefp = VN_CAST(ap, NodeVarRef)) {
            const AstNodeVarRef* const brefp = VN_AS(bp, NodeVarRef);
            if (arefp->access() != brefp->access()) return false;
            if (!(arefp->selfPointer() == brefp->selfPointer())) return false;
            if (arefp->classOrPackagep() != brefp->classOrPackagep()) return false;
            if (!arefp->varp() || !brefp->varp()) return false;
            if (!sameVar(arefp->varp(), brefp->varp())) return false;
        } else {
            if (!ap->isSame(bp)) return false;
            // AstNodeCCall::sameNode does not compare the self pointer
            if (const AstCCall* const acallp = VN_CAST(ap, CCall)) {
                if (!(acallp->selfPointer() == VN_AS(bp, CCall)->selfPointer())) return false;
            }
            // No sameNode override: compare the function
            if (const AstAddrOfCFunc* const aaddrp = VN_CAST(ap, AddrOfCFunc)) {
                if (aaddrp->funcp() != VN_AS(bp, AddrOfCFunc)->funcp()) return false;
            }
        }
        return sameList(ap->op1p(), bp->op1p()) && sameList(ap->op2p(), bp->op2p())
               && sameList(ap->op3p(), bp->op3p()) && sameList(ap->op4p(), bp->op4p());
    }
    bool sameList(const AstNode* ap, const AstNode* bp) {
        for (; ap || bp; ap = ap->nextp(), bp = bp->nextp()) {
            if (!ap || !bp || !sameNode(ap, bp)) return false;
        }
        return true;
    }

public:
    // The local in 'b' that corresponds to local 'ap' in 'a' (after a successful match)
    AstVar* mapped(const AstVar* ap) const { return const_cast<AstVar*>(m_fwd.at(ap)); }
    // Compare one statement (not its successors). Mapping persists across calls.
    bool same(const AstNode* ap, const AstNode* bp) { return sameNode(ap, bp); }
};

// Hash consistent with StmtMatcher: locals hash by width only
V3Hash hashTree(const AstNode* nodep) {
    V3Hash hash{static_cast<uint32_t>(nodep->type())};
    if (nodep->dtypep()) hash += nodep->dtypep()->width();
    if (const AstNodeVarRef* const refp = VN_CAST(nodep, NodeVarRef)) {
        if (refp->varp() && !isLocal(refp->varp())) {
            hash += static_cast<const void*>(refp->varp());
            hash += refp->selfPointer().asString();
        }
    } else {
        hash += nodep->name();
    }
    for (const AstNode* const opp : {nodep->op1p(), nodep->op2p(), nodep->op3p(), nodep->op4p()}) {
        for (const AstNode* np = opp; np; np = np->nextp()) hash += hashTree(np);
    }
    return hash;
}

// Can this statement move into another function?
bool shareable(AstNode* stmtp) {
    bool ok = true;
    stmtp->foreach([&](const AstNode* np) {
        if (!ok) return;
        if (VN_IS(np, CReturn) || VN_IS(np, JumpGo) || VN_IS(np, JumpBlock) || VN_IS(np, CAwait)
            || VN_IS(np, Delay) || VN_IS(np, Fork)
            || VN_IS(np, Var)
            // Point to other nodes, but sameNode does not compare them
            || VN_IS(np, Disable) || VN_IS(np, ConstraintRef) || VN_IS(np, RSProdItem)
            || VN_IS(np, RandSequence) || VN_IS(np, NodeFTaskRef)) {
            ok = false;
        } else if (const AstNodeVarRef* const refp = VN_CAST(np, NodeVarRef)) {
            if (!refp->varp() || refp->varScopep())
                ok = false;
            else if (isLocal(refp->varp()) && refp->varp()->lifetime().isStatic())
                ok = false;
        } else if (const AstText* const textp = VN_CAST(np, Text)) {
            // Raw C++ might use a local by name, return or suspend
            const string& text = textp->text();
            for (const char* const word : {"return", "goto", "co_", "static", "__V"}) {
                if (text.find(word) != string::npos) ok = false;
            }
        }
    });
    return ok;
}

//######################################################################

class InstShareVisitor final {
    // TYPES
    using LocalRefs = std::unordered_map<const AstVar*, int>;  // Local -> references
    struct Seq final {
        AstCFunc* m_funcp;  // Function
        const LocalRefs* m_localRefsp;  // References to each local in the whole function
        std::vector<AstNode*> m_stmts;  // A list of statements in it
        std::vector<uint32_t> m_hashes;  // Hash of each statement
        std::vector<int> m_nodes;  // Node count of each statement
        std::vector<bool> m_ok;  // Statement may be shared
        std::vector<bool> m_taken;  // Statement is part of a chosen run
    };
    struct Occ final {
        size_t m_seq;
        size_t m_start;
    };
    struct Run final {
        std::vector<Occ> m_occs;  // First is the copy that moves into the shared function
        size_t m_len;
    };
    struct Cand final {
        Occ m_occ;  // Another position starting with an equal statement
        size_t m_len;  // Number of equal statements from there
    };
    using LocalMap = std::map<const AstVar*, AstVar*>;  // Local of the first copy -> this copy's

    // STATE
    VDouble0 m_statRuns;  // Shared functions created
    VDouble0 m_statCalls;  // Occurrences replaced by calls
    VDouble0 m_statStmts;  // Statements removed (all but one copy)
    VDouble0 m_statNodes;  // Nodes removed (all but one copy)
    VDouble0 m_statArgs;  // Locals passed by reference
    VDouble0 m_statHotNodes;  // Nodes in functions that are not slow, before sharing

    // METHODS
    static bool candidate(const AstCFunc* funcp) {
        return funcp->isLoose() && !funcp->isStatic() && funcp->rtnTypeVoid() == "void"
               && !funcp->argsp() && !funcp->isCoroutine() && !funcp->needsVlProcess()
               && !funcp->entryPoint() && !funcp->funcPublic() && !funcp->isConstructor()
               && !funcp->isDestructor() && !funcp->dpiExportDispatcher()
               && !funcp->dpiExportImpl() && !funcp->dpiImportWrapper() && !funcp->recursive();
    }

    static int countNodes(const Seq& seq, size_t start, size_t len) {
        int n = 0;
        for (size_t k = start; k < start + len; ++k) n += seq.m_nodes[k];
        return n;
    }

    // Locals referenced in the range, in order of first reference, into 'localsr', and those
    // also referenced elsewhere in the function into 'escapingr'. False if one is not
    // declared in the function.
    static bool rangeLocals(const Seq& seq, size_t start, size_t len,
                            std::vector<AstVar*>& localsr, std::set<const AstVar*>& escapingr) {
        std::map<const AstVar*, int> counts;
        for (size_t k = start; k < start + len; ++k) {
            seq.m_stmts[k]->foreach([&](const AstNodeVarRef* refp) {
                AstVar* const varp = refp->varp();
                if (!isLocal(varp)) return;
                if (!counts[varp]++) localsr.push_back(varp);
            });
        }
        for (const auto& it : counts) {
            const auto fit = seq.m_localRefsp->find(it.first);
            UASSERT_OBJ(fit != seq.m_localRefsp->end(), it.first, "Reference not counted");
            if (fit->second != it.second) escapingr.insert(it.first);
        }
        // Must be declared in this function (not an argument)
        std::set<const AstVar*> declared;
        for (AstVar* vp = seq.m_funcp->varsp(); vp; vp = VN_AS(vp->nextp(), Var)) {
            declared.insert(vp);
        }
        for (AstVar* const varp : localsr) {
            if (!declared.count(varp)) return false;
        }
        return true;
    }

    // Code removed by sharing 'nodes' nodes in 'copies' copies, net of the calls
    static long savings(long copies, int nodes, size_t args) {
        return (copies - 1) * nodes - copies * (CALL_NODES + ARG_NODES * static_cast<long>(args));
    }

    // Locals of the run's first copy into 'localsr', each copy's corresponding locals into
    // 'localMapsr'. Returns the locals (of the first copy) that are referenced outside the
    // run in any copy: these become reference arguments.
    static std::set<const AstVar*> collectArgLocals(const std::vector<Seq>& seqs, const Run& run,
                                                    std::vector<AstVar*>& localsr,
                                                    std::vector<LocalMap>& localMapsr) {
        const Seq& first = seqs[run.m_occs[0].m_seq];
        const size_t firstStart = run.m_occs[0].m_start;
        std::set<const AstVar*> escaping;
        UASSERT_OBJ(rangeLocals(first, firstStart, run.m_len, localsr, escaping), first.m_funcp,
                    "Checked when choosing the run");
        std::set<const AstVar*> argsr;
        for (const Occ& o : run.m_occs) {
            const Seq& seq = seqs[o.m_seq];
            StmtMatcher matcher;
            for (size_t k = 0; k < run.m_len; ++k) {
                UASSERT_OBJ(
                    matcher.same(first.m_stmts[firstStart + k], seq.m_stmts[o.m_start + k]),
                    seq.m_stmts[o.m_start + k], "Checked when choosing the run");
            }
            std::vector<AstVar*> occLocals;
            std::set<const AstVar*> occEscaping;
            UASSERT_OBJ(rangeLocals(seq, o.m_start, run.m_len, occLocals, occEscaping),
                        seq.m_funcp, "Checked when choosing the run");
            localMapsr.emplace_back();
            for (AstVar* const varp : localsr) {
                AstVar* const occVarp = matcher.mapped(varp);
                localMapsr.back().emplace(varp, occVarp);
                if (occEscaping.count(occVarp)) argsr.insert(varp);
            }
        }
        return argsr;
    }

    // The copies of the 'len' statements at position 'i' of seqs[s]: this one, and the
    // candidates that do not overlap an earlier copy and whose locals are declared in their
    // functions. A single hot copy shared with cold copies (e.g. combinational logic in the
    // settle functions of a singleton) only saves cold code but adds a call on the hot path:
    // it is left out.
    static Run makeRun(const std::vector<Seq>& seqs, size_t s, size_t i,
                       const std::vector<Cand>& cands, size_t len) {
        Run run;
        run.m_len = len;
        run.m_occs.push_back({s, i});
        for (const Cand& c : cands) {
            if (c.m_len < len) continue;
            bool overlaps = false;
            for (const Occ& o : run.m_occs) {
                if (o.m_seq == c.m_occ.m_seq && o.m_start < c.m_occ.m_start + len
                    && c.m_occ.m_start < o.m_start + len) {
                    overlaps = true;
                }
            }
            if (overlaps) continue;
            std::vector<AstVar*> otherLocals;
            std::set<const AstVar*> otherEscaping;
            if (!rangeLocals(seqs[c.m_occ.m_seq], c.m_occ.m_start, len, otherLocals,
                             otherEscaping)) {
                continue;
            }
            run.m_occs.push_back(c.m_occ);
        }
        const auto isFast = [&](const Occ& o) { return !seqs[o.m_seq].m_funcp->slow(); };
        if (std::count_if(run.m_occs.begin(), run.m_occs.end(), isFast) == 1) {
            run.m_occs.erase(std::find_if(run.m_occs.begin(), run.m_occs.end(), isFast));
        }
        return run;
    }

    std::vector<Run> findRuns(std::vector<Seq>& seqs) {
        std::unordered_map<uint32_t, std::vector<Occ>> index;
        for (size_t s = 0; s < seqs.size(); ++s) {
            for (size_t i = 0; i < seqs[s].m_stmts.size(); ++i) {
                if (seqs[s].m_ok[i]) index[seqs[s].m_hashes[i]].push_back({s, i});
            }
        }
        std::vector<Run> runs;
        for (size_t s = 0; s < seqs.size(); ++s) {
            Seq& seq = seqs[s];
            for (size_t i = 0; i < seq.m_stmts.size(); ++i) {
                if (seq.m_taken[i] || !seq.m_ok[i]) continue;
                // Longest match at each other position starting with an equal statement
                std::vector<Cand> cands;
                size_t examined = 0;
                for (const Occ& occ : index[seq.m_hashes[i]]) {
                    if (occ.m_seq == s && occ.m_start == i) continue;
                    if (++examined > MAX_CANDIDATES) break;
                    const Seq& other = seqs[occ.m_seq];
                    StmtMatcher matcher;
                    size_t len = 0;
                    while (i + len < seq.m_stmts.size()
                           && occ.m_start + len < other.m_stmts.size()) {
                        const size_t a = i + len;
                        const size_t b = occ.m_start + len;
                        // Ranges in the same function must not overlap
                        if (occ.m_seq == s && (a == occ.m_start || b == i)) break;
                        if (seq.m_taken[a] || !seq.m_ok[a] || other.m_taken[b] || !other.m_ok[b])
                            break;
                        if (seq.m_hashes[a] != other.m_hashes[b]) break;
                        if (!matcher.same(seq.m_stmts[a], other.m_stmts[b])) break;
                        ++len;
                    }
                    if (len) cands.push_back({occ, len});
                }
                UINFO(9, "  stmt " << s << ":" << i << " nodes=" << seq.m_nodes[i]
                                   << " cands=" << cands.size() << " maxlen="
                                   << (cands.empty()
                                           ? 0
                                           : std::max_element(cands.begin(), cands.end(),
                                                              [](const Cand& x, const Cand& y) {
                                                                  return x.m_len < y.m_len;
                                                              })
                                                 ->m_len)
                                   << " " << seq.m_stmts[i]);
                if (cands.empty()) continue;
                // Run lengths by estimated saving. The estimate counts as arguments the locals
                // of this copy referenced outside the range; the arguments of all copies are
                // counted once the copies are known.
                std::vector<size_t> lens;
                for (const Cand& c : cands) lens.push_back(c.m_len);
                std::sort(lens.begin(), lens.end());
                lens.erase(std::unique(lens.begin(), lens.end()), lens.end());
                std::vector<std::pair<long, size_t>> choices;  // (saving, length)
                for (const size_t len : lens) {
                    const int nodes = countNodes(seq, i, len);
                    if (nodes < MIN_RUN_NODES) continue;
                    std::vector<AstVar*> locals;
                    std::set<const AstVar*> escaping;
                    if (!rangeLocals(seq, i, len, locals, escaping)) continue;
                    if (escaping.size() > MAX_ARGS) continue;
                    long copies = 1;
                    for (const Cand& c : cands) copies += c.m_len >= len;
                    const long saved = savings(copies, nodes, escaping.size());
                    if (saved > 0) choices.emplace_back(saved, len);
                }
                // Most saving first; equal savings stay shortest first
                std::stable_sort(
                    choices.begin(), choices.end(),
                    [](const std::pair<long, size_t>& a, const std::pair<long, size_t>& b) {
                        return a.first > b.first;
                    });
                for (const std::pair<long, size_t>& choice : choices) {
                    const size_t len = choice.second;
                    Run run = makeRun(seqs, s, i, cands, len);
                    if (run.m_occs.size() < 2) continue;
                    std::vector<AstVar*> locals;
                    std::vector<LocalMap> localMaps;
                    const size_t args = collectArgLocals(seqs, run, locals, localMaps).size();
                    const Occ& first = run.m_occs[0];
                    const long saved
                        = savings(static_cast<long>(run.m_occs.size()),
                                  countNodes(seqs[first.m_seq], first.m_start, len), args);
                    UINFO(9, "    len=" << len << " copies=" << run.m_occs.size()
                                        << " args=" << args << " saved=" << saved);
                    if (args > MAX_ARGS || saved <= 0) continue;
                    for (const Occ& o : run.m_occs) {
                        for (size_t k = 0; k < len; ++k)
                            seqs[o.m_seq].m_taken[o.m_start + k] = true;
                    }
                    runs.push_back(std::move(run));
                    break;
                }
            }
        }
        return runs;
    }

    void share(AstNodeModule* modp, std::vector<Seq>& seqs, const Run& run, int number) {
        const Seq& first = seqs[run.m_occs[0].m_seq];
        const size_t firstStart = run.m_occs[0].m_start;
        FileLine* const flp = first.m_stmts[firstStart]->fileline();
        std::vector<AstVar*> locals;
        std::vector<LocalMap> localMaps;
        const std::set<const AstVar*> argLocals = collectArgLocals(seqs, run, locals, localMaps);

        bool slow = true;
        for (const Occ& o : run.m_occs) slow &= seqs[o.m_seq].m_funcp->slow();
        AstCFunc* const newp
            = new AstCFunc{flp, "_inst_share__" + cvtToStr(number), first.m_funcp->scopep(), ""};
        newp->isStatic(false);
        newp->isLoose(true);
        newp->slow(slow);
        newp->declPrivate(first.m_funcp->declPrivate());
        modp->addStmtsp(newp);
        std::map<const AstVar*, AstVar*> argOf;  // Local of the first copy -> argument
        for (AstVar* const varp : locals) {
            if (!argLocals.count(varp)) continue;
            AstVar* const argp = new AstVar{varp->fileline(), VVarType::PORT, varp->name(), varp};
            argp->lifetime(VLifetime::AUTOMATIC_EXPLICIT);
            argp->funcLocal(true);
            argp->direction(VDirection::REF);
            newp->addArgsp(argp);
            argOf.emplace(varp, argp);
        }
        ++m_statRuns;
        m_statArgs += argOf.size();

        for (size_t n = 0; n < run.m_occs.size(); ++n) {
            const Seq& seq = seqs[run.m_occs[n].m_seq];
            const size_t start = run.m_occs[n].m_start;
            AstCCall* const callp = new AstCCall{flp, newp};
            callp->dtypeSetVoid();
            callp->selfPointer(VSelfPointerText{VSelfPointerText::This{}});
            for (AstVar* const varp : locals) {
                if (!argLocals.count(varp)) continue;
                callp->addArgsp(new AstVarRef{flp, localMaps[n].at(varp), VAccess::READWRITE});
            }
            seq.m_stmts[start]->addHereThisAsNext(callp->makeStmt());
            ++m_statCalls;
            for (size_t k = start; k < start + run.m_len; ++k) {
                AstNode* const stmtp = seq.m_stmts[k]->unlinkFrBack();
                if (n == 0) {
                    newp->addStmtsp(VN_AS(stmtp, NodeStmt));
                } else {
                    ++m_statStmts;
                    m_statNodes += seq.m_nodes[k];
                    VL_DO_DANGLING(stmtp->deleteTree(), stmtp);
                }
            }
            // Locals confined to the run: the first copy's move, the others' go away.
            // Arguments' locals stay in the callers.
            for (AstVar* const varp : locals) {
                if (argLocals.count(varp)) continue;
                AstVar* const occVarp = localMaps[n].at(varp);
                occVarp->unlinkFrBack();
                if (n == 0) {
                    newp->addVarsp(occVarp);
                } else {
                    VL_DO_DANGLING(occVarp->deleteTree(), occVarp);
                }
            }
        }
        // The moved statements refer to the arguments instead of the caller's locals
        newp->foreach([&](AstNodeVarRef* refp) {
            const auto it = argOf.find(refp->varp());
            if (it != argOf.end()) refp->varp(it->second);
        });
    }

    static void addSeq(std::vector<Seq>& seqs, AstCFunc* funcp, const LocalRefs* localRefsp,
                       AstNode* stmtsp) {
        if (!stmtsp) return;
        seqs.emplace_back();
        Seq& seq = seqs.back();
        seq.m_funcp = funcp;
        seq.m_localRefsp = localRefsp;
        for (AstNode* sp = stmtsp; sp; sp = sp->nextp()) {
            seq.m_stmts.push_back(sp);
            seq.m_hashes.push_back(hashTree(sp).value());
            seq.m_nodes.push_back(sp->nodeCount());
            seq.m_ok.push_back(shareable(sp));
            seq.m_taken.push_back(false);
        }
    }

    void processModule(AstNodeModule* modp) {
        std::vector<AstCFunc*> funcps;
        for (AstNode* np = modp->stmtsp(); np; np = np->nextp()) {
            AstCFunc* const funcp = VN_CAST(np, CFunc);
            if (funcp && candidate(funcp)) funcps.push_back(funcp);
        }
        if (funcps.size() < 2) return;
        std::map<const AstCFunc*, LocalRefs> localRefs;
        // Level 0: function bodies
        std::vector<Seq> seqs;
        for (AstCFunc* const funcp : funcps)
            addSeq(seqs, funcp, &localRefs[funcp], funcp->stmtsp());
        int number = 0;
        for (int depth = 0; depth <= MAX_DEPTH && !seqs.empty(); ++depth) {
            // References to locals as they are now (earlier levels moved some statements)
            for (AstCFunc* const funcp : funcps) {
                LocalRefs& refs = localRefs[funcp];
                refs.clear();
                funcp->foreach([&](const AstNodeVarRef* refp) {
                    if (isLocal(refp->varp())) ++refs[refp->varp()];
                });
            }
            const std::vector<Run> runs = findRuns(seqs);
            UINFO(4, "Module " << modp->prettyNameQ() << " depth " << depth << ": " << seqs.size()
                               << " statement lists, " << runs.size() << " shared runs");
            for (const Run& run : runs) share(modp, seqs, run, number++);
            // Next level: branches of the 'if' statements not shared
            std::vector<Seq> inner;
            for (const Seq& seq : seqs) {
                for (size_t i = 0; i < seq.m_stmts.size(); ++i) {
                    if (seq.m_taken[i]) continue;
                    if (AstIf* const ifp = VN_CAST(seq.m_stmts[i], If)) {
                        addSeq(inner, seq.m_funcp, seq.m_localRefsp, ifp->thensp());
                        addSeq(inner, seq.m_funcp, seq.m_localRefsp, ifp->elsesp());
                    }
                }
            }
            seqs = std::move(inner);
        }
    }

public:
    // CONSTRUCTORS
    explicit InstShareVisitor(AstNetlist* netlistp) {
        // Size of the design's hot code: nodes in functions that are not slow. Sharing
        // splits hot code at calls, which costs registers and memory traffic around each
        // call; it pays when the hot code is large enough that the code it removes relieves
        // instruction cache pressure.
        for (AstNodeModule* modp = netlistp->modulesp(); modp;
             modp = VN_AS(modp->nextp(), NodeModule)) {
            for (AstNode* np = modp->stmtsp(); np; np = np->nextp()) {
                const AstCFunc* const funcp = VN_CAST(np, CFunc);
                if (funcp && !funcp->slow()) m_statHotNodes += funcp->nodeCount();
            }
        }
        if (static_cast<double>(m_statHotNodes) < v3Global.opt.instShareMinSize()) {
            UINFO(4, "Hot code " << static_cast<double>(m_statHotNodes) << " nodes, below "
                                 << v3Global.opt.instShareMinSize() << ": not sharing");
            return;
        }
        for (AstNodeModule* modp = netlistp->modulesp(); modp;
             modp = VN_AS(modp->nextp(), NodeModule)) {
            // Only modules with instances: not the top (a singleton), classes or packages
            if (modp->isTop() || !VN_IS(modp, Module)) continue;
            processModule(modp);
        }
    }
    ~InstShareVisitor() {
        V3Stats::addStat("Optimizations, Inst share functions", m_statRuns);
        V3Stats::addStat("Optimizations, Inst share calls", m_statCalls);
        V3Stats::addStat("Optimizations, Inst share statements removed", m_statStmts);
        V3Stats::addStat("Optimizations, Inst share nodes removed", m_statNodes);
        V3Stats::addStat("Optimizations, Inst share arguments", m_statArgs);
        V3Stats::addStat("Optimizations, Inst share hot nodes", m_statHotNodes);
    }
};

}  // namespace

//######################################################################
// InstShare class functions

void V3InstShare::instShareAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { InstShareVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("instshare", 0, dumpTreeEitherLevel() >= 3);
}
