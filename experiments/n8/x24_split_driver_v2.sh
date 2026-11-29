#!/bin/zsh
# X24 grand split-tranche driver, v1 (2026-11-29).  RESUMABLE emit-and-compile loop
# for the remaining split chunks after the full subdivision lands.
#
# Prerequisites:
#   - x24_split_pieces_v1.jsonl (the full 36,779-root subdivision; produced by
#     `python3 -I x24_split_scale_v1.py x24_split_pieces_v1.jsonl`)
#
# For each chunk index i in the given range (default 1..16):
#   1. emit Fresh/X24Split_S<i>.lean from the piece file (distinct-key dedup +
#      128-record segment decides + one chunkCover totality; every record
#      re-verified against exact paramsOK data-side before emission)
#   2. compile ONCE (the contended-machine discipline) and gate from that complete
#      run: exit 0, 0 error lines, 0 sorry lines, every axiom footprint
#      [propext, Classical.choice, Quot.sound]
#   3. on PASS: git add + commit ('n8: X24 splits —' prefix); on FAIL: stop and
#      report (no partial landing)
#
# usage: zsh x24_split_driver_v1.sh [firstIdx] [lastIdx] [nchunks]
set -e
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
EXP="/Users/trentpalelei/Desktop/Math Ex/experiments/n8"
FIRST=${1:-2}
LAST=${2:-16}
NCH=${3:-16}
cd "$EXP"
LP_RAW=$(cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" && lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
for i in $(seq "$FIRST" "$LAST"); do
  # the landed S01/S02 cover roots [0,256) and [256,1280); the 36-chunk scheme's
  # chunk i covers [(i-1)*1022, i*1022) — name chunks CONTINUOUSLY (chunk i of 36
  # -> S(i+1)) so chunk 2 (which covers [1022,2044), overlapping the landed S02's
  # tail harmlessly) becomes S03, and no landed file is overwritten
  NAME=$(printf 'S%02d' "$((i + 1))")
  if [ -f "$FRESH/build/Fresh/X24Split_${NAME}.olean" ]; then
    echo "chunk $NAME already compiled — skip"
    continue
  fi
  echo "=== chunk $NAME: emit ==="
  python3 -I x24_split_chunk_gen_v1.py x24_split_pieces_v1.jsonl "$i" "$NCH" "$FRESH/Fresh" "$NAME"
  echo "=== chunk $NAME: compile (one at a time) ==="
  cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner"
  cd "$FRESH"
  LEAN_PATH="$LP" lean "Fresh/X24Split_${NAME}.lean" -R . -o "build/Fresh/X24Split_${NAME}.olean" > "/tmp/x24${NAME}.log" 2>&1
  EC=$?
  cd "$EXP"
  ERR=$(grep -cE 'error' "/tmp/x24${NAME}.log" || true)
  SOR=$(grep -cE 'sorry' "/tmp/x24${NAME}.log" || true)
  BAD=$(grep -E 'depends on axioms' "/tmp/x24${NAME}.log" | grep -vcE '\[propext, Classical.choice, Quot.sound\]' || true)
  echo "chunk $NAME: exit=$EC errors=$ERR sorries=$SOR bad-axioms=$BAD"
  if [ "$EC" = "0" ] && [ "$ERR" = "0" ] && [ "$SOR" = "0" ] && [ "$BAD" = "0" ]; then
    cd "/Users/trentpalelei/Desktop/Math Ex"
    git add "$FRESH/Fresh/X24Split_${NAME}.lean"
    git commit -m "n8: X24 splits — grand split chunk ${NAME} LANDED+GATED (exit 0, 0 errors, 0 sorries, all axiom footprints [propext, choice, Quot.sound] from the single complete run)"
    cd "$EXP"
  else
    echo "chunk $NAME FAILED the gate — stopping; log at /tmp/x24${NAME}.log"
    exit 1
  fi
done
echo "driver: all requested chunks landed"
