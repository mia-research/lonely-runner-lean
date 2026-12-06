#!/bin/bash
# nstar6_queue_bands_v2.sh -- compile NStar6 tree files sequentially, ONE lean compile at a
# time (2026-12-06).  Usage: nstar6_queue_bands_v2.sh <A1> <A2> ...
# Per band: Res file first, then chunks c0..cN in numeric order, then the band totality file.
# Resumable: skips files whose .olean already exists.  Gate: exit 0 + zero 'error' lines.
set -u
LP_RAW=$(cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" && lake env printenv LEAN_PATH)
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1
LOG="queue_bands.log"
echo "queue start $(date): bands $*" >> "$LOG"

compile_one () {
  F="$1"; O="$2"
  if [ -f "$O" ]; then echo "skip $F" >> "$LOG"; return 0; fi
  T0=$(date +%s)
  OUT=$(LEAN_PATH="$LP" lean "$F" -R . -o "$O" 2>&1)
  RC=$?
  T1=$(date +%s)
  NC=$(echo "$OUT" | grep -c "error" || true)
  AX=$(echo "$OUT" | grep "depends on axioms" | grep -v "propext, choice, Quot.sound" | grep -v "propext, Classical.choice, Quot.sound" | head -2)
  echo "$(basename $F) rc=$RC errlines=$NC t=$((T1-T0))s" >> "$LOG"
  if [ -n "$AX" ]; then echo "AXIOM-DEVIATION: $AX" >> "$LOG"; fi
  if [ $RC -ne 0 ] || [ "$NC" != "0" ]; then
    echo "$OUT" | grep "error" | head -3 >> "$LOG"
    echo "STOP at $F" >> "$LOG"
    return 1
  fi
  return 0
}

for A in "$@"; do
  compile_one "Fresh/NStarSixTree_Band${A}Res.lean" "build/Fresh/NStarSixTree_Band${A}Res.olean" || exit 1
  # count the chunks of this band by listing the emitted files
  for F in $(ls Fresh/NStarSixTree_B${A}c*.lean | sort -t c -k2 -n); do
    B=$(basename "$F" .lean)
    compile_one "$F" "build/Fresh/$B.olean" || exit 1
  done
  compile_one "Fresh/NStarSixTree_Band${A}.lean" "build/Fresh/NStarSixTree_Band${A}.olean" || exit 1
done
echo "queue done $(date)" >> "$LOG"
