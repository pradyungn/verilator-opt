#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import vltest_bootstrap

test.scenarios('vlt')

test.compile(verilator_flags2=['-fpheasant', '--stats', '--pheasant-min-gate-cost', '20'])

# Clean flags must start dirty whatever the reset values
test.execute(all_run_flags=['+verilator+rand+reset+2'])

test.file_grep(test.stats, r'Pheasant, cost, gated, clocked\s+[1-9]')
test.file_grep(test.stats, r'Pheasant, cost, ungated, clocked, shared target\s+[1-9]')
test.file_grep(test.stats, r'Pheasant, cost, ungated, impure\s+[1-9]')
# Commits run only if their bodies ran
files = test.glob_some(test.obj_dir + "/" + test.vm_prefix + "___024root*.cpp")
test.file_grep_any(files, r'if \(vlSelfRef.__VnbaPheasantRan\[')

test.passes()
