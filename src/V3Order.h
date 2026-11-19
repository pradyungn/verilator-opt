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

#ifndef VERILATOR_V3ORDER_H_
#define VERILATOR_V3ORDER_H_

#include "config_build.h"
#include "verilatedos.h"

#include <functional>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>

class AstCFunc;
class AstVarScope;

namespace V3Sched {
class ProcessList;
class CovergroupRefBindings;
class TriggerKit;
};  // namespace V3Sched

//============================================================================

namespace V3Order {

// Callable to add the indices of extra external triggers of a variable to the given set
using ExternalTriggersProvider = std::function<void(const AstVarScope*, std::set<uint32_t>&)>;

// What Pheasant activity gating of a region needs to know about logic outside that region
struct PheasantCtx final {
    using Parts = std::vector<std::pair<uint32_t, uint32_t>>;

    // Variables written by logic other than the logic of the gated region
    std::unordered_set<const AstVarScope*> m_externalWrites;
    std::unordered_map<const AstVarScope*, Parts> m_externalWriteParts;
};

// Create the PheasantCtx of a region, given its logic and all logic outside it that may run during
// evaluation
PheasantCtx pheasantCtx(const std::vector<const V3Sched::ProcessList*>& regionLogic,
                        const std::vector<const V3Sched::ProcessList*>& otherLogic) VL_MT_DISABLED;

// Order the given logic into a function. With a non-null 'pheasantCtxp', apply Pheasant
// activity gating to it (serial only).
AstCFunc* order(const std::vector<V3Sched::ProcessList*>& logic,  //
                const V3Sched::TriggerKit& trigKit,  //
                AstVarScope* trigVscp,  //
                const V3Sched::CovergroupRefBindings& cgRefBindings,  //
                const string& tag,  //
                bool parallel,  //
                bool slow,  //
                const ExternalTriggersProvider& externalTriggers,  //
                const PheasantCtx* pheasantCtxp = nullptr) VL_MT_DISABLED;

};  // namespace V3Order

#endif  // Guard
