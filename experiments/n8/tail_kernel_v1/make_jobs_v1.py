"""Build the compile jobfiles for the TailW build (E984).

Order per check: all chunk data files (in slice, then chunk order), then the
26 slice files.  Chunk files must compile before their slice; slices before
the kernel files (listed separately).

Usage: python3 make_jobs_v1.py <which> <jobfile> [--slices-only]
"""

import json, os, sys

FRESH = "/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"


def main():
    which = sys.argv[1]
    out = sys.argv[2]
    slices_only = "--slices-only" in sys.argv
    lines = []
    missing = []
    for a in range(1, 27):
        mp = os.path.join(FRESH, "Fresh", "TailW", which,
                          f"manifest_{which}_{a:02d}.json")
        if not os.path.exists(mp):
            missing.append(a)
            continue
        m = json.load(open(mp))
        if m["fails"] or any(c["file"] is None for c in m["chunks"]):
            missing.append(a)
            continue
        if not slices_only:
            for c in m["chunks"]:
                lines.append(f"Fresh/TailW/{which}/{c['file']}")
        lines.append(f"Fresh/TailW/{which}/Slice{a:02d}.lean")
    with open(out, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"{which}: {len(lines)} jobs -> {out}; missing slices: {missing}")
    if missing:
        sys.exit(1)


if __name__ == "__main__":
    main()
