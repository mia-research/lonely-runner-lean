#!/bin/zsh
# Full certificate extraction for the four width checks (E984), parallel per slice.
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
cd "/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"
JOBS=/tmp/tailw_jobs_v1.txt
: > "$JOBS"
for which in cap17 cap51 twofast threefast; do
  for a in $(seq 1 26); do
    printf '%s %s\n' "$which" "$a" >> "$JOBS"
  done
done
wc -l "$JOBS"
cat > /tmp/tailw_worker_v1.sh <<'EOS'
#!/bin/zsh
which="$1"
a="$2"
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
cd "/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"
nice -n 19 python3 extract_width_v1.py "$which" "$a" "$FRESH/Fresh/TailW/$which"
EOS
chmod +x /tmp/tailw_worker_v1.sh
xargs -P 6 -n 2 /tmp/tailw_worker_v1.sh < "$JOBS"
echo "ALL EXTRACTION DONE"
