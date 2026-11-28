"""Source audit for the E984 tail-kernel build (the axiom gate).

Scans every NEW source of this build for the banned tokens, raw and with
comments stripped (the campaign's E937 convention), and reports the counts.
Also prints the axiom footprints recorded in the compile logs.

Usage: python3 audit_sources_v1.py
"""

import glob, os, re, sys

FRESH = "/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"
V1 = "/Users/trentpalelei/Desktop/Math Ex/experiments/n8/tail_kernel_v1"

NEW_FILES = (
    [os.path.join(FRESH, "Fresh", "TailWidthCertCode.lean"),
     os.path.join(FRESH, "Fresh", "TailWidthCert.lean"),
     os.path.join(FRESH, "Fresh", "TailSlowWidthKernel.lean"),
     os.path.join(FRESH, "Fresh", "TailTwoFastKernel.lean")]
    + sorted(glob.glob(os.path.join(FRESH, "Fresh", "TailW", "*", "S*.lean")))
)

BANNED = re.compile(r"sorry|native_decide|unsafe|implemented_by|extern|axiom|admit")


def strip_comments(s):
    s = re.sub(r"/-[-!].*?(-)/", " ", s, flags=re.S)
    s = re.sub(r"--[^\n]*", " ", s)
    return s


def main():
    raw_hits = []
    stripped_hits = []
    n_files = 0
    for p in NEW_FILES:
        if not os.path.exists(p):
            continue
        n_files += 1
        s = open(p, encoding="utf-8").read()
        for m in BANNED.finditer(s):
            raw_hits.append((os.path.relpath(p, FRESH), m.group(0)))
        for m in BANNED.finditer(strip_comments(s)):
            stripped_hits.append((os.path.relpath(p, FRESH), m.group(0)))
    print(f"files scanned: {n_files}")
    print(f"raw banned-token matches: {len(raw_hits)}")
    for f, t in raw_hits[:20]:
        print("  RAW:", f, t)
    print(f"comment-stripped banned-token matches: {len(stripped_hits)}")
    for f, t in stripped_hits[:20]:
        print("  STRIPPED:", f, t)
    # axiom footprints from the build logs
    for log in sorted(glob.glob(os.path.join(V1, "*.log"))):
        txt = open(log, errors="replace").read()
        for line in txt.splitlines():
            if "depends on axioms" in line:
                ok = ("sorryAx" not in line and "native" not in line)
                print(("OK  " if ok else "BAD "), line.strip()[:150])


if __name__ == "__main__":
    main()
