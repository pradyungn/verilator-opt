// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Block code ordering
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
//
//  Class used to construct AstCFuncs from a sequence of OrderLogicVertex's
//
//*************************************************************************

#ifndef VERILATOR_V3ORDERCFUNCEMITTER_H_
#define VERILATOR_V3ORDERCFUNCEMITTER_H_

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3Graph.h"
#include "V3OrderGraph.h"
#include "V3Sched.h"

#include <limits>
#include <map>
#include <vector>

class V3OrderCFuncEmitter final {
    // The trigger vector the ordered logic is sensitive to
    AstVarScope* const m_trigVscp;
    // Name component to add to function - must be unique
    const std::string m_tag;
    // True if creating slow functions
    const bool m_slow;
    // Whether to split functions
    const bool m_split = v3Global.opt.outputSplitCFuncs();
    // Size of code emitted so in the current function - for splitting
    size_t m_size = 0;
    // Maximum size of code per function
    const size_t m_splitSize = []() -> size_t {
        // Don't want to split with procCFuncs
        if (v3Global.opt.profCFuncs()) return std::numeric_limits<size_t>::max();
        // Otherwise split at the specified size (- 1, so we can do >= comparison)
        if (const size_t limit = v3Global.opt.outputSplitCFuncs()) return limit - 1;
        return std::numeric_limits<size_t>::max();
    }();
    // Current function being populated
    AstCFunc* m_funcp = nullptr;
    // The AstIf gating the current supernode, which its statements go under, if gated
    AstIf* m_gatep = nullptr;
    // Function holding the logic of the current gated supernode, called under m_gatep. The gate
    // and notification stay outside, so identical bodies of different instances can combine.
    AstCFunc* m_bodyp = nullptr;
    // Whether emitting a supernode, which must stay in one function
    bool m_inSupernode = false;
    // Function ordinals to ensure unique names
    std::map<std::pair<AstNodeModule*, std::string>, unsigned> m_funcNums;
    // The resulting ordered CFuncs with the trigger conditions needed to call them
    std::vector<std::pair<AstCFunc*, const OrderDomain*>> m_result;

    // Create a unique name for a new function
    std::string cfuncName(FileLine* flp, AstScope* scopep, AstNodeModule* modp,
                          const OrderLogicVertex* lVtxp) {
        std::string name = "_" + m_tag;
        name += lVtxp->hybridp() ? "_hybrid" : lVtxp->comb() ? "_comb" : "_sequent";
        name += "__" + scopep->nameDotless();
        name += "__" + std::to_string(m_funcNums[{modp, name}]++);
        if (v3Global.opt.profCFuncs()) name += "__PROF__" + flp->profileFuncname();
        return name;
    }

public:
    // CONSTRUCTOR
    V3OrderCFuncEmitter(AstVarScope* trigVscp, const std::string& tag, bool slow)
        : m_trigVscp{trigVscp}
        , m_tag{tag}
        , m_slow{slow} {}
    VL_UNCOPYABLE(V3OrderCFuncEmitter);
    VL_UNMOVABLE(V3OrderCFuncEmitter);

    // Create a new function for the given logic if there is no current one
    void ensureFunction(FileLine* flp, const OrderLogicVertex* lVtxp) {
        if (m_funcp) return;
        UASSERT(!m_size, "Should have used forceNewFunction");
        AstNodeProcedure* const procp = lVtxp->nodep();
        AstScope* const scopep = lVtxp->scopep();
        AstNodeModule* const modp = scopep->modp();
        const std::string name = cfuncName(flp, scopep, modp, lVtxp);
        m_funcp = new AstCFunc{flp, name, scopep, procp->isSuspendable() ? "VlCoroutine" : ""};
        if (procp->needsVlProcess()) m_funcp->setNeedsVlProcess();
        m_funcp->isStatic(false);
        m_funcp->isLoose(true);
        m_funcp->slow(m_slow);
        scopep->addBlocksp(m_funcp);
        // Record function and sensitivity to call it with
        m_result.emplace_back(m_funcp, lVtxp->domainp());
    }

    // Add statements to the current function, under the supernode gate if there is one
    void addStmts(AstNodeStmt* stmtsp) {
        if (m_gatep) {
            m_gatep->addThensp(stmtsp);
        } else {
            m_funcp->addStmtsp(stmtsp);
        }
        // If splitting, add in the size of the code we just added
        if (m_split) {
            for (AstNode* nodep = stmtsp; nodep; nodep = nodep->nextp()) {
                m_size += nodep->nodeCount();
            }
        }
    }

    // Force the creation of a new function
    void forceNewFunction() {
        UASSERT(!m_inSupernode, "Cannot split a supernode");
        m_size = 0;
        m_funcp = nullptr;
    }

    // Start emitting a supernode starting with 'lVtxp': all logic up to endSupernode goes into
    // one function. With 'condp', the logic goes into a function of its own, called under
    // 'if (condp)' in that function, after 'prep', and addStmts adds under the 'if'. Returns the
    // outer function.
    AstCFunc* beginSupernode(const OrderLogicVertex* lVtxp, AstNodeExpr* condp,
                             AstNodeStmt* prep = nullptr) {
        UASSERT_OBJ(!m_inSupernode, lVtxp->nodep(), "Supernodes cannot nest");
        UASSERT_OBJ(!lVtxp->nodep()->isSuspendable(), lVtxp->nodep(),
                    "Suspendable logic cannot be in a supernode");
        if (v3Global.opt.profCFuncs() || m_size >= m_splitSize) forceNewFunction();
        if (!m_result.empty() && m_result.back().second != lVtxp->domainp()) forceNewFunction();
        ensureFunction(lVtxp->nodep()->fileline(), lVtxp);
        m_inSupernode = true;
        if (condp) {
            if (prep) m_funcp->addStmtsp(prep);
            m_gatep = new AstIf{condp->fileline(), condp};
            m_funcp->addStmtsp(m_gatep);
            FileLine* const flp = lVtxp->nodep()->fileline();
            AstScope* const scopep = lVtxp->scopep();
            const std::string name = cfuncName(flp, scopep, scopep->modp(), lVtxp) + "__pheasant";
            m_bodyp = new AstCFunc{flp, name, scopep, ""};
            m_bodyp->isStatic(false);
            m_bodyp->isLoose(true);
            m_bodyp->slow(m_slow);
            scopep->addBlocksp(m_bodyp);
        }
        return m_funcp;
    }

    // Finish the current supernode, ending it with the given statements (may be nullptr)
    void endSupernode(AstNodeStmt* stmtsp) {
        UASSERT(m_inSupernode, "Not in a supernode");
        if (m_bodyp) {
            AstCCall* const callp = new AstCCall{m_bodyp->fileline(), m_bodyp};
            callp->dtypeSetVoid();
            m_gatep->addThensp(callp->makeStmt());
            m_bodyp = nullptr;
        }
        if (stmtsp) addStmts(stmtsp);
        m_gatep = nullptr;
        m_inSupernode = false;
    }

    // Retrieve list of statements which when executed will call the constructed functions
    AstIf* getStmts() {
        // The resulting list of statements we are constructing here
        AstIf* stmtsp = nullptr;
        // Current AstIf doing the trigger condition check
        AstIf* currp = nullptr;
        // The domain of the previously emitted logic
        const OrderDomain* prevDomainp = nullptr;
        // Call each function under an AstIf that checks for the trigger condition
        for (const auto& pair : m_result) {
            AstCFunc* const cfuncp = pair.first;
            const OrderDomain* const domainp = pair.second;
            // Create a new AstIf if the trigger is different
            if (domainp != prevDomainp) {
                prevDomainp = domainp;
                FileLine* const flp = m_trigVscp->fileline();
                const std::set<uint32_t>& triggers = domainp->triggers();
                AstTriggered* const condp
                    = new AstTriggered{flp, m_trigVscp, {triggers.begin(), triggers.end()}};
                currp = new AstIf{flp, condp};
                stmtsp = AstNode::addNext(stmtsp, currp);
            }
            // Call function when triggered
            AstCCall* const callp = new AstCCall{cfuncp->fileline(), cfuncp};
            callp->dtypeSetVoid();
            currp->addThensp(callp->makeStmt());
        }
        // Result is now spent, reset the emitter state
        m_result.clear();
        forceNewFunction();
        // Return the list of statements
        return stmtsp;
    }

    // Emit one logic vertex
    void emitLogic(const OrderLogicVertex* lVtxp) {
        // Sensitivity domain of logic we are emitting
        const OrderDomain* const domainp = lVtxp->domainp();
        // We move the logic (process) into a CFunc
        AstNodeProcedure* const procp = lVtxp->nodep();

        // Some properties to consider
        const bool suspendable = procp->isSuspendable();

        if (m_inSupernode) {
            UASSERT_OBJ(m_result.back().second == domainp, procp,
                        "Supernode logic must have one domain");
        } else {
            // Put suspendable processes into individual functions on their own
            if (suspendable) forceNewFunction();
            // When profCFuncs, create a new function for each logic vertex
            if (v3Global.opt.profCFuncs()) forceNewFunction();
            // If the new domain is different, force a new function as it needs to
            // be called under different trigger conditions
            if (!m_result.empty() && m_result.back().second != domainp) forceNewFunction();
        }

        // Process the procedure per statement, so we can split CFuncs within it
        AstNodeStmt* const headp = procp->stmtsp();
        UASSERT_OBJ(headp, procp, "Empty process should have been deleted earlier");
        headp->unlinkFrBackWithNext();
        // 'procp' is no longer needed but the OrderGraph still references
        // it (for debug dump). Its ProcessList deletes it in V3Order.
        // Process each statement in the list starting at headp
        for (AstNodeStmt *currp = headp, *nextp; currp; currp = nextp) {
            nextp = VN_AS(currp->nextp(), NodeStmt);
            // Unlink the current statement from the next statement (if any)
            if (nextp) nextp->unlinkFrBackWithNext();
            // Split the function if too large, but don't split suspendable processes or
            // supernodes
            if (!suspendable && !m_inSupernode && m_size >= m_splitSize) forceNewFunction();
            // Create a new function if we don't have a current one
            ensureFunction(currp->fileline(), lVtxp);
            // Add the code to the current function
            if (m_bodyp) {
                m_bodyp->addStmtsp(currp);
            } else {
                addStmts(currp);
            }
        }
        // Put suspendable processes into individual functions on their own
        if (suspendable) forceNewFunction();
    }
};

#endif  // Guard
