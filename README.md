# 598APE Final Project

This is a fork of Verilator with the optimizations from our report. It builds like
normal Verilator, and pulls in [RTLMeter](https://github.com/verilator/rtlmeter) as a
submodule for benchmarking:

```bash
git submodule update --init
autoconf && ./configure && make -j8
```

For convenience, we have provided a script that builds and runs any RTLMeter case
with this Verilator. Any extra flags are passed straight to Verilator, so you can
turn on our features with the flags below. Every run rebuilds from scratch into
`work/`, and prints the simulation speed when it finishes.

```bash
#USAGE:
./bench.sh <Design:config:test | corundum> [--hgp] [verilator flags...]

# Example:
./bench.sh XiangShan:mini-chisel6:dhry
./bench.sh XiangShan:mini-chisel6:dhry -fpheasant

# Compare two runs (from inside rtlmeter/):
cd rtlmeter && ./rtlmeter compare ../work/XiangShan_mini-chisel6_dhry ../work/XiangShan_mini-chisel6_dhry_-fpheasant
```

The same script also runs the [Corundum](https://github.com/corundum/corundum) 100G NIC
(`mqnic_core_pcie_us`, included in `corundum/`), which is driven by a cocotb (Python)
testbench. The first run creates a Python environment in `corundum/venv` with cocotb.
It prints the simulation's wall time, which includes the Python testbench:

```bash
./bench.sh corundum
./bench.sh corundum -finst-share -fpheasant
```

We recommend `XiangShan:mini-chisel6:dhry` as the benchmark, as it is the design where
HGP actually changes the thread mapping. Instance sharing needs repeated module instances
to do anything, so try it on a design like `BlackParrot:4x4:dhry` instead.

## Features

**Activity gating (Pheasant):** `-fpheasant`. Single-threaded only. You can tune it with
`--pheasant-partition-size <cost>` (default 500) and `--pheasant-min-gate-cost <cost>`
(default 300).

**Instance code sharing:** `-finst-share`, with `--inst-share-min-size <n>` as the size
threshold.

**HGP thread mapping:** `--hgp --threads 4`. This needs Mt-KaHyPar, which you can build
once with:

```bash
git clone --recursive -b esa2026 https://github.com/kahypar/mt-kahypar.git
cd mt-kahypar && cmake --preset default -B build -DKAHYPAR_DOWNLOAD_TBB=ON -DKAHYPAR_DISABLE_HWLOC=ON
cmake --build build --target MtKaHyPar -j8
export MTKAHYPAR=$PWD/build/mt-kahypar/application/MtKaHyPar
```

Compare it against a plain `--threads 4` run, not a single-threaded one.
