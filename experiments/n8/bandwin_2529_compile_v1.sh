#!/bin/zsh
# bandwin_2529_compile_v1.sh -- sequential (ONE lean at a time) compile +
# axiom gate for the BandWin2529 tranche.  Per chunk: exit 0 required, every
# '#print axioms' set must be a subset of {propext, Classical.choice,
# Quot.sound}; sorryAx anywhere = FAIL.  Logs per-chunk wall time.
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
LOG="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/bandwin_2529_compile_v1.log"
cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" || exit 1
LP_RAW=$(lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1
N=${1:-153}
START=${2:-0}
: > "$LOG"
for c in $(seq $START $((N-1))); do
  t0=$(date +%s)
  OUT=$(LEAN_PATH="$LP" lean "Fresh/BandWin2529_$c.lean" -R . -o "build/Fresh/BandWin2529_$c.olean" 2>&1)
  rc=$?
  t1=$(date +%s)
  bad=$(echo "$OUT" | grep -c "sorryAx")
  axok=$(echo "$OUT" | grep "depends on axioms" | grep -vc "propext, Classical.choice, Quot.sound")
  errs=$(echo "$OUT" | grep -c "error")
  if [ $rc -ne 0 ] || [ "$bad" -ne 0 ] || [ "$axok" -ne 0 ] || [ "$errs" -ne 0 ]; then
    echo "CHUNK $c: FAIL rc=$rc sorryAx=$bad axbad=$axok errs=$errs $((t1-t0))s" | tee -a "$LOG"
    echo "$OUT" | head -30 | tee -a "$LOG"
    exit 1
  fi
  nax=$(echo "$OUT" | grep -c "depends on axioms")
  echo "CHUNK $c: OK $((t1-t0))s axioms-sets=$nax" | tee -a "$LOG"
done
echo "ALL $N CHUNKS GATED" | tee -a "$LOG"
