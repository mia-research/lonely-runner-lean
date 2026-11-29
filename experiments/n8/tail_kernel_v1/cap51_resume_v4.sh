#!/bin/zsh
# cap51 tail resume (E984 remnant): (1) the 3,385-job partial chunk batch,
# (2) slice-2 extraction (the BLOCKED-monster run), (3) assemble + full jobs
# + remaining compiles, (4) the two kernel files, (5) gate_v1.lean.
V1="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
EXP="/Users/trentpalelei/Desktop/Math Ex/experiments/n8"
cd "$EXP"

echo "phase 1: slice-2 extraction (nice, CPU-parallel with the lean batch) $(date)"
nice -n 15 python3 "$EXP/tail_kernel_v1/extract_width_v1.py" cap51 2 \
  "$FRESH/Fresh/TailW/cap51" > "$EXP/tail_kernel_v1/extract_s2_resume.log" 2>&1 &
EXTRACT_PID=$!

echo "phase 2: partial chunk batch (3,385 jobs) $(date)"
"$V1/compile_batch_v1.sh" "$V1/jobs_cap51_partial_v1.txt" "$V1/build_cap51_v1.tsv" || {
  echo "PARTIAL BATCH FAILED"; kill $EXTRACT_PID 2>/dev/null; exit 1; }

echo "phase 3: wait for slice-2 manifest $(date)"
wait $EXTRACT_PID

echo "phase 4: assemble + jobs + remaining compiles $(date)"
python3 "$V1/assemble_slices_v1.py" cap51 > "$V1/assemble_cap51_v1.log" 2>&1 || {
  echo "ASSEMBLE FAILED cap51"; exit 1; }
python3 "$V1/make_jobs_v1.py" cap51 "$V1/jobs_cap51_v1.txt" || {
  echo "JOBS FAILED cap51"; exit 1; }
"$V1/compile_batch_v1.sh" "$V1/jobs_cap51_v1.txt" "$V1/build_cap51_v1.tsv" || {
  echo "COMPILE FAILED cap51"; exit 1; }
echo "cap51 complete $(date)" > "$V1/CAP51_ALLDONE_v1"

cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" || exit 1
LP_RAW=$(lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1
for rel in Fresh/TailSlowWidthKernel.lean Fresh/TailTwoFastKernel.lean; do
  ( ulimit -s 65520; LEAN_PATH="$LP" lean -s 1048576 "$rel" -R . -o "build/${rel%.lean}.olean" ) \
    > "$V1/kernel_$(basename "$rel" .lean)_v2.log" 2>&1
  echo -e "${rel}\tkernel\trc=$?\t$(date)" >> "$EXP/tail_kernel_v1/build_kernels_v2.tsv"
done
( ulimit -s 65520; LEAN_PATH="$LP" lean -s 1048576 "$EXP/tail_kernel_v1/gate_v1.lean" -R . ) \
  > "$EXP/tail_kernel_v1/gate_v1.out" 2>&1
echo "E984 TAIL ALL DONE $(date)" > "$V1/E984_DONE_v1"
echo "resume chain complete $(date)"
