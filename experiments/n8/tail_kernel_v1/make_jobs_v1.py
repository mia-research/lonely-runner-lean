"""Build the compile jobfiles for the TailW build (E984).

Order per check: all chunk data files (in slice, then chunk order), then the
26 slice files.  Chunk files must compile before their slice; slices before
the kernel files (listed separately).

Usage: python3 make_jobs_v1.py <which> <jobfile> [--slices-only]
"""

import json, os, sys
sys.set_int_max_str_digits(0)  # subtree codes exceed the 4300-digit default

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
        if m["fails"] or any(c.get("file") is None and c.get("kind") != "cut"
                             for c in m["chunks"]):
            missing.append(a)
            continue
        if not slices_only:
            for c in m["chunks"]:
                if c.get("kind") == "cut":
                    for f in c["files"]:
                        lines.append(f"Fresh/TailW/{which}/{f['file']}")
                else:
                    lines.append(f"Fresh/TailW/{which}/{c['file']}")
        sl = f"Fresh/TailW/{which}/Slice{a:02d}.lean"
        lines.append(sl)
    kept = []
    skipped = 0
    for rel in lines:
        olean = os.path.join(FRESH, "build", rel[:-5] + ".olean")
        src = os.path.join(FRESH, rel)
        if os.path.exists(olean) and os.path.getmtime(olean) > os.path.getmtime(src):
            skipped += 1
            continue
        kept.append(rel)
    with open(out, "w") as f:
        f.write("\n".join(kept) + "\n")
    print(f"{which}: {len(kept)} jobs ({skipped} up-to-date skipped) -> {out}; "
          f"missing slices: {missing}")
    if missing:
        sys.exit(1)


if __name__ == "__main__":
    main()
