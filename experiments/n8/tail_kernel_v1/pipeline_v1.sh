#!/bin/zsh
# Per-check pipeline: wait for manifests -> assemble slices -> compile chunks+slices.
# ONE lean process at a time. Usage: pipeline_v1.sh <which>
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
V1="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"
which="$1"

# wait for all 26 manifests of this check
until [ $(ls "$FRESH/Fresh/TailW/$which/" 2>/dev/null | grep -c manifest) -ge 26 ]; do
  sleep 30
done
python3 "$V1/assemble_slices_v1.py" "$which" > "$V1/assemble_${which}_v1.log" 2>&1 || {
  echo "ASSEMBLE FAILED for $which"; exit 1; }
python3 "$V1/make_jobs_v1.py" "$which" "$V1/jobs_${which}_v1.txt" || {
  echo "JOBS FAILED for $which"; exit 1; }
"$V1/compile_batch_v1.sh" "$V1/jobs_${which}_v1.txt" "$V1/build_${which}_v1.tsv"
echo "PIPELINE DONE: $which"
