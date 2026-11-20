#!/usr/bin/env bash
# Usage: ./bench.sh <Design:config:test> [--hgp] [verilator flags...]
# Builds and runs an RTLMeter case with this Verilator; results go to work/<case and flags>.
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

cd "$ROOT/rtlmeter"
[ -d venv ] || make venv
run() { ./rtlmeter run --cases "$CASE" --compileArgs "${FLAGS[*]:-}" "$@"; }

if [ $HGP = 1 ]; then
  [[ "${FLAGS[*]:-}" == *threads* ]] || { echo "--hgp needs --threads N (N >= 2)"; exit 1; }
  : "${MTKAHYPAR:?set MTKAHYPAR to the MtKaHyPar binary}"
  mkdir -p "$WORK/hgp"
  # Dump the task graph, map it offline, then rebuild with the new map.
  VERILATOR_HGP_DUMP=$WORK/hgp/graph.txt VERILATOR_HGP_DATA=1 run --workRoot "$WORK.dump" --nExecute 0
  "$ROOT/nodist/hgp_frontier_map" "$WORK/hgp/graph.txt" "$WORK/hgp/out" --tool "$MTKAHYPAR"
  export VERILATOR_HGP_MAP=$WORK/hgp/out/hgp.map
fi
run --workRoot "$WORK"
./rtlmeter report "$WORK"
echo "Results in $WORK"
