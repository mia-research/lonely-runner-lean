#!/bin/zsh
# Sequential compiler for the TailW data/slice/kernel files (E984).
# ONE lean process at a time, per the contended-machine discipline.
# Usage: compile_batch_v1.sh <jobfile>
# Each jobfile line: <path-relative-to-Fresh-root>   (compiled to build/<path>.olean)
# rc, seconds and a scan of the output are appended to the TSV named by $2 (default: build_tailw_v1.tsv).
set -u
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
JOBFILE="$1"
TSV="${2:-/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1/build_tailw_v1.tsv}"
cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" || exit 1
LP_RAW=$(lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1
while IFS= read -r rel; do
  [ -z "$rel" ] && continue
  case "$rel" in \#*) continue;; esac
  out="build/${rel%.lean}.olean"
  mkdir -p "$(dirname "$out")"
  start=$(date +%s)
  errfile=$(mktemp)
  ( ulimit -s 65520; LEAN_PATH="$LP" lean -s 1048576 "$rel" -R . -o "$out" ) > "$errfile" 2>&1
  rc=$?
  end=$(date +%s)
  dt=$((end - start))
  bad=$(grep -cE "sorry|native_decide|declaration uses|error:" "$errfile")
  echo -e "${rel}\trc=${rc}\t${dt}s\tbad=${bad}" >> "$TSV"
  if [ "$rc" -ne 0 ] || [ "$bad" -ne 0 ]; then
    echo "FAILED: $rel (rc=$rc, bad=$bad)"
    grep -E "error:|sorry|native_decide" "$errfile" | head -5
    rm -f "$errfile"
    exit 1
  fi
  rm -f "$errfile"
done < "$JOBFILE"
echo "BATCH DONE: $JOBFILE"
