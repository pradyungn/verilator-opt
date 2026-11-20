#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('simulator')
test.sim_time = 11000

test.compile(verilator_flags2=["-finst-share", "--inst-share-min-size", "0", "--stats"])

if test.vlt_all:
    # Sharing must actually happen in this test
    for stat in ("functions", "calls", "statements removed"):
        found = test.file_grep(test.stats, r'Optimizations, Inst share ' + stat + r'\s+(\d+)')
        if found and int(found[0]) == 0:
            test.error("No inst share " + stat)

test.execute()

test.passes()
