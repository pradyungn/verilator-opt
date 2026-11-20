#!/usr/bin/env bash
# Usage: ./bench.sh <Design:config:test | corundum> [--hgp] [verilator flags...]
# Builds and runs an RTLMeter case (or the Corundum NIC testbench) with this Verilator;
# results go to work/<case and flags>.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
export VERILATOR_ROOT=$ROOT PATH=$ROOT/bin:$PATH
unset VERILATOR_HGP_DUMP VERILATOR_HGP_DATA VERILATOR_HGP_MAP

[ $# -ge 1 ] || { sed -n 2p "$0"; exit 1; }
CASE=$1
shift
HGP=0
FLAGS=()
for arg in "$@"; do
  if [ "$arg" = --hgp ]; then HGP=1; else FLAGS+=("$arg"); fi
done
NAME=$(echo "$CASE" "$@" | tr -cs 'A-Za-z0-9.+=-' _)
WORK=$ROOT/work/${NAME%_}
rm -rf "$WORK" "$WORK.dump"  # Always rebuild, so results never come from an older Verilator

if [ $HGP = 1 ]; then
  [[ "${FLAGS[*]:-}" == *threads* ]] || { echo "--hgp needs --threads N (N >= 2)"; exit 1; }
  : "${MTKAHYPAR:?set MTKAHYPAR to the MtKaHyPar binary}"
  mkdir -p "$WORK/hgp"
fi
# Map the dumped task graph offline, then use the map for the real build
hgp_map() {
  "$ROOT/nodist/hgp_frontier_map" "$WORK/hgp/graph.txt" "$WORK/hgp/out" --tool "$MTKAHYPAR"
  export VERILATOR_HGP_MAP=$WORK/hgp/out/hgp.map
}

if [ "$CASE" = corundum ]; then
  # Corundum 100G NIC (mqnic_core_pcie_us), driven by a cocotb (Python) testbench
  TB=$ROOT/corundum/fpga/common/tb/mqnic_core_pcie_us
  VENV=$ROOT/corundum/venv
  if [ ! -x "$VENV/bin/python" ]; then
    python3 -m venv "$VENV"
    "$VENV/bin/pip" install -q cocotb==1.9.2 cocotb-bus==0.3.0 cocotb-test==0.3.0 \
      cocotbext-axi==0.1.28 cocotbext-eth==0.1.28 cocotbext-pcie==0.2.16 scapy==2.8.0 pytest
  fi
  export PATH=$VENV/bin:$PATH
  # Corundum's RTL trips lint warnings and uses parameters before declaring them
  ARGS="-Wno-fatal -Wno-USEBEFOREDECL ${FLAGS[*]:-}"
  mk() { make -C "$TB" SIM=verilator EXTRA_ARGS="$ARGS" BUILD_ARGS="-j$(nproc)" "$@"; }
  if [ $HGP = 1 ]; then
    VERILATOR_HGP_DUMP=$WORK/hgp/graph.txt VERILATOR_HGP_DATA=1 mk SIM_BUILD="$WORK.dump" "$WORK.dump/Vtop"
    hgp_map
  fi
  mkdir -p "$WORK"
  mk SIM_BUILD="$WORK" "$WORK/Vtop" > "$WORK/build.log" 2>&1 || { tail -20 "$WORK/build.log"; exit 1; }
  start=$(date +%s.%N)
  mk SIM_BUILD="$WORK" COCOTB_RESULTS_FILE="$WORK/results.xml" > "$WORK/run.log" 2>&1
  end=$(date +%s.%N)
  if grep -q failure "$WORK/results.xml"; then echo "Corundum test FAILED (see $WORK/run.log)"; exit 1; fi
  echo "Corundum test passed; simulation wall time: $(awk "BEGIN{printf \"%.1f\", $end - $start}") s"
  echo "Results in $WORK"
  exit 0
fi

cd "$ROOT/rtlmeter"
[ -d venv ] || make venv
run() { ./rtlmeter run --cases "$CASE" --compileArgs "${FLAGS[*]:-}" "$@"; }

if [ $HGP = 1 ]; then
  # Dump the task graph, map it offline, then rebuild with the new map.
  VERILATOR_HGP_DUMP=$WORK/hgp/graph.txt VERILATOR_HGP_DATA=1 run --workRoot "$WORK.dump" --nExecute 0
  hgp_map
fi
run --workRoot "$WORK"
./rtlmeter report "$WORK"
echo "Results in $WORK"
