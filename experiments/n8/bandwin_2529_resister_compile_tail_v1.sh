#!/bin/zsh
# bandwin_2529_resister_compile_tail_v1.sh -- DETACHED, RESUMABLE, GUARDED
# compile tail for the RESISTER stratum (1,103 chunks + BandWin2529RGrand).
#
# GUARD: does NOT start while the main stratum's detached tail
# (bandwin_2529_compile_tail_v1.sh) is alive; it starts only after that tail
# reports TRANCHE COMPLETE (or its BandWin2529Grand.olean exists with no
# main-tail process alive).  While waiting it polls every 120 s and logs the
# wait -- the compile queue belongs to the main tail (and cap51's batch) until
# then.
#
# SELF-RESUME: on start, chunks whose olean is newer than their source are
# skipped (covers the 3 spot-gated chunks and any interrupted previous run);
# after an abort, re-running this script continues from the log's last OK.
# ONE lean at a time; per-chunk axiom gate (exit 0, every axiom set a subset
# of {propext, Classical.choice, Quot.sound}, no sorryAx).
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
RLOG="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/bandwin_2529_resister_compile_tail_v1.log"
MLOG="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/bandwin_2529_compile_tail_v1.log"
cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" || exit 1
LP_RAW=$(lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1

# ---- the guard ----
while true; do
  if grep -q "TRANCHE COMPLETE" "$MLOG" 2>/dev/null; then
    echo "R-TAIL GUARD: main tail reports TRANCHE COMPLETE $(date)" >> "$RLOG"
    break
  fi
  if ! pgrep -f "bandwin_2529_compile_tail_v1.sh" > /dev/null 2>&1; then
    if [ -f "build/Fresh/BandWin2529Grand.olean" ]; then
      echo "R-TAIL GUARD: no main-tail process; main Grand.olean present $(date)" >> "$RLOG"
      break
    fi
    echo "R-TAIL GUARD: main tail dead without completing -- WAITING for its restart (not starving it) $(date)" >> "$RLOG"
  else
    echo "R-TAIL GUARD: main tail alive -- waiting $(date)" >> "$RLOG"
  fi
  sleep 120
done

# ---- self-resume: start index = last OK + 1 (fresh-olean skip handles the rest) ----
START=0
if [ -f "$RLOG" ]; then
  LAST=$(grep ": OK" "$RLOG" | tail -1 | sed -E 's/CHUNK ([0-9]+): OK.*/\1/')
  if [ -n "$LAST" ]; then START=$((LAST + 1)); fi
fi
echo "R-TAIL START $(date) from chunk $START" >> "$RLOG"
for c in $(seq $START 1102); do
  SRC="Fresh/BandWin2529R_$c.lean"
  OL="build/Fresh/BandWin2529R_$c.olean"
  if [ -f "$OL" && ! "$SRC" -nt "$OL" ]; then
    echo "CHUNK $c: SKIP (olean fresh)" >> "$RLOG"
    continue
  fi
  t0=$(date +%s)
  OUT=$(LEAN_PATH="$LP" lean "$SRC" -R . -o "$OL" 2>&1)
  rc=$?
  t1=$(date +%s)
  bad=$(echo "$OUT" | grep -c "sorryAx")
  axok=$(echo "$OUT" | grep "depends on axioms" | grep -vc "propext, Classical.choice, Quot.sound")
  errs=$(echo "$OUT" | grep -c "error")
  if [ $rc -ne 0 ] || [ "$bad" -ne 0 ] || [ "$axok" -ne 0 ] || [ "$errs" -ne 0 ]; then
    echo "CHUNK $c: FAIL rc=$rc sorryAx=$bad axbad=$axok errs=$errs $((t1-t0))s" >> "$RLOG"
    echo "$OUT" | head -30 >> "$RLOG"
    echo "R-TAIL ABORT $(date)" >> "$RLOG"
    exit 1
  fi
  nax=$(echo "$OUT" | grep -c "depends on axioms")
  echo "CHUNK $c: OK $((t1-t0))s axioms-sets=$nax" >> "$RLOG"
done
echo "ALL R CHUNKS 0..1102 GATED $(date)" >> "$RLOG"
# ---- R Grand ----
t0=$(date +%s)
OUT=$(LEAN_PATH="$LP" lean "Fresh/BandWin2529RGrand.lean" -R . -o "build/Fresh/BandWin2529RGrand.olean" 2>&1)
rc=$?
t1=$(date +%s)
bad=$(echo "$OUT" | grep -c "sorryAx")
axok=$(echo "$OUT" | grep "depends on axioms" | grep -vc "propext, Classical.choice, Quot.sound")
errs=$(echo "$OUT" | grep -c "error")
if [ $rc -ne 0 ] || [ "$bad" -ne 0 ] || [ "$axok" -ne 0 ] || [ "$errs" -ne 0 ]; then
  echo "R-GRAND: FAIL rc=$rc sorryAx=$bad axbad=$axok errs=$errs $((t1-t0))s" >> "$RLOG"
  echo "$OUT" | head -40 >> "$RLOG"
  echo "R-TAIL ABORT $(date)" >> "$RLOG"
  exit 1
fi
echo "R-GRAND: OK $((t1-t0))s axioms-sets=$(echo "$OUT" | grep -c 'depends on axioms')" >> "$RLOG"
echo "RESISTER TRANCHE COMPLETE: 1103 chunks + RGrand, all gated standard-three $(date)" >> "$RLOG"
