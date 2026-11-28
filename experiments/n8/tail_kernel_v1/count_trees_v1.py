"""Sample tree sizes (nodes/leaves) for the four width accepts."""
import sys, time
sys.path.insert(0, "/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1")
from width_model import root_box, cover_with, root_tuples, all_tuples

which = sys.argv[1]
mode = sys.argv[2] if len(sys.argv) > 2 else "sample"

tuples = all_tuples()
print(f"{which}: total roots {len(tuples)}")

if mode == "sample":
    # every 40th root, to extrapolate
    sample = tuples[::40]
    t0 = time.time()
    tot_n = tot_l = 0
    maxn = maxl = 0
    for t in sample:
        ok, n, l = cover_with(which, root_box(*t), 32)
        assert ok, f"FAILED at {t}"
        tot_n += n
        tot_l += l
        maxn = max(maxn, n)
        maxl = max(maxl, l)
    dt = time.time() - t0
    k = len(tuples) / len(sample)
    print(f"sample {len(sample)} roots in {dt:.1f}s: nodes/root avg {tot_n/len(sample):.1f}, "
          f"leaves/root avg {tot_l/len(sample):.2f}, max nodes {maxn}, max leaves {maxl}")
    print(f"extrapolated total nodes {tot_n*k/1e6:.2f}M, leaves {tot_l*k/1e6:.2f}M, "
          f"extraction time ~{dt*k/60:.0f} min")
elif mode == "count":
    t0 = time.time()
    tot_n = tot_l = 0
    maxn = maxl = 0
    fails = []
    for t in tuples:
        ok, n, l = cover_with(which, root_box(*t), 32)
        if not ok:
            fails.append(t)
            continue
        tot_n += n
        tot_l += l
        maxn = max(maxn, n)
        maxl = max(maxl, l)
    dt = time.time() - t0
    print(f"all {len(tuples)} roots in {dt:.1f}s: nodes {tot_n}, leaves {tot_l}, "
          f"max nodes {maxn}, max leaves {maxl}, failures {len(fails)} {fails[:5]}")
