#!/bin/bash
# nstar6_queue_band1_chunks_v1.sh -- compile band-1 chunks sequentially, ONE lean compile at a
# time (2026-12-06).  Resumable: skips chunks whose .olean already exists.  Gates: exit 0,
# zero 'error' lines, and the in-file #print axioms must be [propext, choice, Quot.sound]
# (the grep -c 'depends on axioms' vs 'error' check logs it).
set -u
LP_RAW=$(cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" && lake env printenv LEAN_PATH)
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1
LOG="queue_band1.log"
echo "queue start $(date)" >> "$LOG"
for j in $(seq 0 73); do
  F="Fresh/NStarSixTree_B1c$j.lean"
  O="build/Fresh/NStarSixTree_B1c$j.olean"
  if [ -f "$O" ]; then echo "skip c$j (olean exists)" >> "$LOG"; continue; fi
  T0=$(date +%s)
  OUT=$(LEAN_PATH="$LP" lean "$F" -R . -o "$O" 2>&1)
  RC=$?
  T1=$(date +%s)
  NC=$(echo "$OUT" | grep -c "error" || true)
  AX=$(echo "$OUT" | grep "depends on axioms" | sort -u | head -3)
  echo "c$j rc=$RC errlines=$NC t=$((T1-T0))s $AX" >> "$LOG"
  echo "$OUT" | grep "error" | head -3 >> "$LOG"
  if [ $RC -ne 0 ] || [ "$NC" != "0" ]; then echo "STOP at c$j" >> "$LOG"; exit 1; fi
done
echo "queue done $(date)" >> "$LOG"
