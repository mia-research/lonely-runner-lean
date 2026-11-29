#!/bin/zsh
# cap51 pipeline: waits for slice-2 manifest, assembles, builds jobs, compiles
# through the global lean lock (queues behind other batches).
V1="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
cd "$V1"
until [ -f "$FRESH/Fresh/TailW/cap51/manifest_cap51_2.json" ]; do sleep 60; done
echo "slice 2 manifest present $(date)"
python3 "$V1/assemble_slices_v1.py" cap51 > "$V1/assemble_cap51_v1.log" 2>&1 || {
  echo "ASSEMBLE FAILED cap51"; exit 1; }
python3 "$V1/make_jobs_v1.py" cap51 "$V1/jobs_cap51_v1.txt" || {
  echo "JOBS FAILED cap51"; exit 1; }
"$V1/compile_batch_v1.sh" "$V1/jobs_cap51_v1.txt" "$V1/build_cap51_v1.tsv"
echo "CHECK COMPLETE cap51 $(date)" > "$V1/CAP51_DONE_v1"
echo "cap51 pipeline done $(date)"
