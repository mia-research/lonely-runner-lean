#!/bin/zsh
# Relaunchable extraction runner: skips slices whose manifest already exists.
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
cd "/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"
JOBS=/tmp/tailw_jobs_v2.txt
: > "$JOBS"
for which in cap17 cap51 twofast threefast; do
  for a in $(seq 1 26); do
    if [ ! -f "$FRESH/Fresh/TailW/$which/manifest_${which}_${a}.json" ]; then
      printf '%s %s\n' "$which" "$a" >> "$JOBS"
    fi
  done
done
wc -l "$JOBS"
xargs -P 6 -n 2 /tmp/tailw_worker_v1.sh < "$JOBS"
echo "ALL EXTRACTION DONE"
