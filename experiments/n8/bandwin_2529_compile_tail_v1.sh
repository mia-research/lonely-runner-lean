#!/bin/zsh
# bandwin_2529_compile_tail_v1.sh -- DETACHED compile tail: chunks 12..152 of
# the BandWin2529 tranche (0..11 already gated), then BandWin2529Grand.lean.
# ONE lean at a time; per-chunk axiom gate (exit 0, every axiom set subset of
# {propext, Classical.choice, Quot.sound}, no sorryAx); resumable (pass the
# start index as $1).  Survives the agent session (nohup + setsid).
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
LOG="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/bandwin_2529_compile_tail_v1.log"
cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" || exit 1
LP_RAW=$(lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1
START=${1:-12}
echo "TAIL START $(date) from chunk $START" >> "$LOG"
for c in $(seq $START 152); do
  t0=$(date +%s)
  OUT=$(LEAN_PATH="$LP" lean "Fresh/BandWin2529_$c.lean" -R . -o "build/Fresh/BandWin2529_$c.olean" 2>&1)
  rc=$?
  t1=$(date +%s)
  bad=$(echo "$OUT" | grep -c "sorryAx")
  axok=$(echo "$OUT" | grep "depends on axioms" | grep -vc "propext, Classical.choice, Quot.sound")
  errs=$(echo "$OUT" | grep -c "error")
  if [ $rc -ne 0 ] || [ "$bad" -ne 0 ] || [ "$axok" -ne 0 ] || [ "$errs" -ne 0 ]; then
    echo "CHUNK $c: FAIL rc=$rc sorryAx=$bad axbad=$axok errs=$errs $((t1-t0))s" >> "$LOG"
    echo "$OUT" | head -30 >> "$LOG"
    echo "TAIL ABORT $(date)" >> "$LOG"
    exit 1
  fi
  nax=$(echo "$OUT" | grep -c "depends on axioms")
  echo "CHUNK $c: OK $((t1-t0))s axioms-sets=$nax" >> "$LOG"
done
echo "ALL CHUNKS 0..152 GATED $(date)" >> "$LOG"
# ---- Grand ----
t0=$(date +%s)
OUT=$(LEAN_PATH="$LP" lean "Fresh/BandWin2529Grand.lean" -R . -o "build/Fresh/BandWin2529Grand.olean" 2>&1)
rc=$?
t1=$(date +%s)
bad=$(echo "$OUT" | grep -c "sorryAx")
axok=$(echo "$OUT" | grep "depends on axioms" | grep -vc "propext, Classical.choice, Quot.sound")
errs=$(echo "$OUT" | grep -c "error")
if [ $rc -ne 0 ] || [ "$bad" -ne 0 ] || [ "$axok" -ne 0 ] || [ "$errs" -ne 0 ]; then
  echo "GRAND: FAIL rc=$rc sorryAx=$bad axbad=$axok errs=$errs $((t1-t0))s" >> "$LOG"
  echo "$OUT" | head -40 >> "$LOG"
  echo "TAIL ABORT $(date)" >> "$LOG"
  exit 1
fi
echo "GRAND: OK $((t1-t0))s axioms-sets=$(echo "$OUT" | grep -c 'depends on axioms')" >> "$LOG"
echo "TRANCHE COMPLETE: Data + 153 chunks + Grand, all gated standard-three $(date)" >> "$LOG"
