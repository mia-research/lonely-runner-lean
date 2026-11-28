#!/bin/zsh
# Master driver for the E984 tail-kernel build (detached, resumable).
# 1. extraction (skips finished slices), 2. per-check assemble + compile,
# 3. the two kernel files, 4. DONE marker.
FRESH="/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
V1="/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"
cd "$V1"
echo "master start $(date)"
"$V1/run_extract_v2.sh" || { echo "EXTRACTION FAILED"; exit 1; }
echo "extraction complete $(date)"
for which in cap17 twofast threefast cap51; do
  python3 "$V1/assemble_slices_v1.py" "$which" > "$V1/assemble_${which}_v1.log" 2>&1 || {
    echo "ASSEMBLE FAILED for $which"; exit 1; }
  python3 "$V1/make_jobs_v1.py" "$which" "$V1/jobs_${which}_v1.txt" || {
    echo "JOBS FAILED for $which"; exit 1; }
  "$V1/compile_batch_v1.sh" "$V1/jobs_${which}_v1.txt" "$V1/build_${which}_v1.tsv" || {
    echo "COMPILE FAILED for $which"; exit 1; }
  echo "check complete: $which $(date)"
done
cd "/Users/trentpalelei/Desktop/Math Ex/LonelyRunner" || exit 1
LP_RAW=$(lake env printenv LEAN_PATH)
LP="$FRESH/build:$(echo "$LP_RAW" | tr ':' '\n' | grep -v 'LonelyRunner/.lake/build/lib/lean' | tr '\n' ':')"
cd "$FRESH" || exit 1
for rel in Fresh/TailSlowWidthKernel.lean Fresh/TailTwoFastKernel.lean; do
  ( ulimit -s 65520; LEAN_PATH="$LP" lean -s 1048576 "$rel" -R . -o "build/${rel%.lean}.olean" ) \
    > "$V1/kernel_$(basename "$rel" .lean)_v1.log" 2>&1
  echo -e "${rel}\tkernel\trc=$?\t$(date)" >> "$V1/build_kernels_v1.tsv"
done
echo "MASTER DONE $(date)" > "$V1/MASTER_DONE_v1"
echo "master done $(date)"
