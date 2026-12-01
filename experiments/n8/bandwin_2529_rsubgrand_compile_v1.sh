#!/bin/zsh
# bandwin_2529_rsubgrand_compile_v1.sh -- DETACHED, RESUMABLE, 2-CONCURRENT
# compile queue for the two-level [25,29) RESISTER tranche:
#   11 sub-Grands Fresh/BandWin2529RSub_{0..10}.lean  (~2.5h expected each)
#   then the top  Fresh/BandWin2529RGrand2.lean       (imports all 11).
#
# SELF-RESUME: a sub whose "SUB S: OK" line is already in the queue log is
# skipped; after an abort/interrupt, re-launching this script continues the
# queue.  Per-sub compile output: /tmp/rsub_S.log.  The queue log
# (bandwin_2529_rsubgrand_compile_v1.log) IS the resumable state.
#
# GATE per sub (from its COMPLETE log): exit 0 AND 0 ': error:' lines AND
# 0 sorry AND every '#print axioms' set a subset of
# {propext, Classical.choice, Quot.sound}.  A FAILed sub does NOT abort the
# queue (the architecture's point: the other sub-Grands are unaffected) --
# it is diagnosed + fixed + recompiled in isolation; the top file compiles
# only when all 11 are gated OK.
#
# LAUNCH:  nohup zsh "$N8/bandwin_2529_rsubgrand_compile_v1.sh" >/dev/null 2>&1 &
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
N8="/Users/trentpalelei/Desktop/Math Ex/experiments/n8"
QLOG="$N8/bandwin_2529_rsubgrand_compile_v1.log"
CONC=2
NSUB=11

cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" || exit 1
LP_RAW=$(lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1

echo "RSUB QUEUE START $(date) (CONC=$CONC, pid=$$)" >> "$QLOG"

done_ok () { grep -q "SUB $1: OK" "$QLOG" 2>/dev/null; }

for S in $(seq 0 $((NSUB - 1))); do
  if done_ok "$S"; then
    echo "SUB $S: SKIP (already gated OK)" >> "$QLOG"
    continue
  fi
  # pool throttle: count RUNNING sub-Grand lean processes (pgrep-based --
  # `jobs` inside a command substitution does NOT see the script's job table)
  while [ "$(pgrep -f "lean Fresh/BandWin2529RSub_" | wc -l | tr -d ' ')" -ge "$CONC" ]; do sleep 15; done
  echo "SUB $S: LAUNCH $(date)" >> "$QLOG"
  (
    SRC="Fresh/BandWin2529RSub_$S.lean"
    OL="build/Fresh/BandWin2529RSub_$S.olean"
    LOG="/tmp/rsub_$S.log"
    t0=$(date +%s)
    LEAN_PATH="$LP" lean "$SRC" -R . -o "$OL" > "$LOG" 2>&1
    rc=$?
    t1=$(date +%s)
    errs=$(grep -c ": error:" "$LOG")
    sor=$(grep -c "sorry" "$LOG")
    axbad=$(grep "depends on axioms" "$LOG" | grep -vc "propext, Classical.choice, Quot.sound")
    nax=$(grep -c "depends on axioms" "$LOG")
    if [ "$rc" -eq 0 ] && [ "$errs" -eq 0 ] && [ "$sor" -eq 0 ] && [ "$axbad" -eq 0 ] && [ "$nax" -gt 0 ]; then
      echo "SUB $S: OK $((t1 - t0))s axsets=$nax $(date)" >> "$QLOG"
    else
      echo "SUB $S: FAIL rc=$rc errs=$errs sorry=$sor axbad=$axbad axsets=$nax $((t1 - t0))s $(date)" >> "$QLOG"
      head -30 "$LOG" >> "$QLOG"
    fi
  ) &
  # settle: let the subshell exec lean BEFORE the next iteration's pgrep
  # throttle check, else the count lags and one extra sub launches
  sleep 5
done
wait
echo "RSUB QUEUE SUBS DRAINED $(date)" >> "$QLOG"

# ---- top file: only when all 11 gated OK ----
fails=""
for S in $(seq 0 $((NSUB - 1))); do
  if ! done_ok "$S"; then fails="$fails $S"; fi
done
if [ -n "$fails" ]; then
  echo "TOP: SKIPPED (ungated subs:$fails) $(date)" >> "$QLOG"
  echo "RSUB QUEUE INCOMPLETE $(date)" >> "$QLOG"
  exit 1
fi

if grep -q "TOP: OK" "$QLOG" 2>/dev/null; then
  echo "RESISTER SUB-GRAND TRANCHE COMPLETE (resume: top already gated) $(date)" >> "$QLOG"
  exit 0
fi

LOG="/tmp/rsub_top.log"
t0=$(date +%s)
LEAN_PATH="$LP" lean "Fresh/BandWin2529RGrand2.lean" -R . -o "build/Fresh/BandWin2529RGrand2.olean" > "$LOG" 2>&1
rc=$?
t1=$(date +%s)
errs=$(grep -c ": error:" "$LOG")
sor=$(grep -c "sorry" "$LOG")
axbad=$(grep "depends on axioms" "$LOG" | grep -vc "propext, Classical.choice, Quot.sound")
nax=$(grep -c "depends on axioms" "$LOG")
if [ "$rc" -eq 0 ] && [ "$errs" -eq 0 ] && [ "$sor" -eq 0 ] && [ "$axbad" -eq 0 ] && [ "$nax" -gt 0 ]; then
  echo "TOP: OK $((t1 - t0))s axsets=$nax $(date)" >> "$QLOG"
  echo "RESISTER SUB-GRAND TRANCHE COMPLETE: 11 sub-Grands + Grand2, all gated standard-three $(date)" >> "$QLOG"
else
  echo "TOP: FAIL rc=$rc errs=$errs sorry=$sor axbad=$axbad axsets=$nax $((t1 - t0))s $(date)" >> "$QLOG"
  head -40 "$LOG" >> "$QLOG"
  echo "RSUB QUEUE INCOMPLETE $(date)" >> "$QLOG"
  exit 1
fi
