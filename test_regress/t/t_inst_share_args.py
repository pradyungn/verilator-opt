#!/usr/bin/env python3
# DESCRIPTION: Verilator: Verilog Test driver/expect definition
#
# This program is free software; you can redistribute it and/or modify it
# under the terms of either the GNU Lesser General Public License Version 3
# or the Perl Artistic License Version 2.0.
# SPDX-FileCopyrightText: 2026 Wilson Snyder
# SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0

import glob
import re

import vltest_bootstrap

test.scenarios('simulator')
test.sim_time = 11000

# V3Combine already merges whole identical per-instance functions, so disable it to share runs
test.compile(
    verilator_flags2=["-finst-share", "--inst-share-min-size", "0", "-fno-combine", "--stats"])

if test.vlt_all:
    # Sharing must happen, with at most MAX_ARGS (8) reference arguments per function
    found = test.file_grep(test.stats, r'Optimizations, Inst share functions\s+(\d+)')
    if found and int(found[0]) == 0:
        test.error("No inst share functions")
    nfuncs = 0
    for filename in glob.glob(test.obj_dir + "/*.cpp"):
        with open(filename, encoding="utf8") as fh:
            for m in re.finditer(r'^void \w+___inst_share__\d+\(([^)]*)\) \{', fh.read(), re.M):
                nfuncs += 1
                nargs = m.group(1).count('&')
                if nargs > 8:
                    test.error("Shared function with " + str(nargs) + " reference arguments")
    if nfuncs == 0:
        test.error("No shared function definitions found")

test.execute()

test.passes()
