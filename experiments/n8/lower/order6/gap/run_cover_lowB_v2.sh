#!/bin/sh
# Gap cover search (order6_gap_cover_v1.py) at a lower B: args B lam W; offsets 0..8, cells to side 1/64.
B=$1; L=$2; W=$3; tag=$(echo "B${B}_W${W}" | tr '/' 'o'); s=$(date +%s)
timeout 7200 python3 order6_gap_cover_v1.py $B $L $W 0 8 0 8 64 > cover_lowB_v2_${tag}.out 2>&1
echo "exit $? wall $(( $(date +%s) - s ))" >> cover_lowB_v2_${tag}.out
