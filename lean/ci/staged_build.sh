#!/usr/bin/env bash
# Memory-bounded build for the single-machine cloud run. Run from lean/.
#
#   ci/staged_build.sh [TARGET ...]     (default: Brent.Paper2.DPS48Closure)
#
# 1. A watchdog logs free memory and the largest `lean` processes (with the
#    file each one compiles) every MEM_EVERY seconds to receipts/mem.log, so
#    an out-of-memory run still names the module responsible.
# 2. Heavy modules (ci/heavy_modules.py) are built one at a time in dependency
#    order; their light dependencies still build in parallel.
# 3. The requested targets are then built normally (everything heavy is cached).
set -euo pipefail
TARGETS=("${@:-Brent.Paper2.DPS48Closure}")
LOG=${RECEIPTS:-../receipts}
MEM_EVERY=${MEM_EVERY:-20}
mkdir -p "$LOG"
# Fail before the watchdog or any compiler is started if legacy sources
# have been restored or an active module imports a retired certificate.
python3 ci/active_lean_targets.py --check

( while sleep "$MEM_EVERY"; do
    { date -u +%FT%TZ; free -m | sed -n 2p
      ps -eo rss=,etimes=,args= --sort=-rss | grep -E '[l]ean .*\.lean' | head -8 |
        awk '{f=$NF; for(i=3;i<=NF;i++) if($i ~ /\.lean$/) f=$i; printf "  %7.1f GB %6ss %s\n",$1/1048576,$2,f}'
    } >> "$LOG/mem.log"
  done ) &
WATCH=$!
trap 'kill $WATCH 2>/dev/null || true' EXIT

heavy_output=$(python3 ci/heavy_modules.py "${TARGETS[@]}")
HEAVY=()
if [[ -n "$heavy_output" ]]; then
  mapfile -t HEAVY <<< "$heavy_output"
fi
echo "Staged build: ${#HEAVY[@]} heavy modules, then ${TARGETS[*]}" | tee "$LOG/staged.log"
n=0
for m in "${HEAVY[@]}"; do
  n=$((n+1))
  echo "[$n/${#HEAVY[@]}] $m" | tee -a "$LOG/staged.log"
  { /usr/bin/time -v lake build "+$m"; } >> "$LOG/staged.log" 2>&1 ||
    { echo "FAILED $m" | tee -a "$LOG/staged.log"; tail -40 "$LOG/staged.log"; exit 1; }
  grep -h "Maximum resident" "$LOG/staged.log" | tail -1 | sed "s|^|    $m |" >> "$LOG/heavy-peaks.log" || true
done
for t in "${TARGETS[@]}"; do
  { /usr/bin/time -v lake build "+$t"; } 2>&1 | tee -a "$LOG/staged.log"
done
