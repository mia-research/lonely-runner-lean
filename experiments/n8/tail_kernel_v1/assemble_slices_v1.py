"""Slice assembler for the width-check certificates (E984).

Reads the manifests emitted by extract_width_v1.py and writes, per check and
per slice a = 1..26, the slice-assembly file Fresh/TailW/<which>/SliceNN.lean:
the seg_join chain over the chunk theorems, ending in

    theorem <which>_sliceNN : ∀ t ∈ rootTuples a, WidthOK copies cap den (rootOf t)

Usage: python3 assemble_slices_v1.py <which>
"""

import json, os, sys

FRESH = "/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"

WHICH = {
    "cap17":     (0, 17, 25),
    "cap51":     (0, 51, 64),
    "twofast":   (1, 17, 10),
    "threefast": (2, 17, 6),
}


def main():
    which = sys.argv[1]
    copies, cap, den = WHICH[which]
    outdir = os.path.join(FRESH, "Fresh", "TailW", which)
    total_chunks = 0
    missing = []
    for a in range(1, 27):
        mp = os.path.join(outdir, f"manifest_{which}_{a:02d}.json")
        if not os.path.exists(mp):
            missing.append(a)
            continue
        m = json.load(open(mp))
        if m["fails"]:
            missing.append(a)
            continue
        chunks = m["chunks"]
        if any(c["file"] is None for c in chunks):
            missing.append(a)
            continue
        total_chunks += len(chunks)
        imports = [f"import Fresh.TailW.{which}.{c['file'][:-5]}" for c in chunks]
        ns = f"Fresh.TailWidthCert.TailW.{which}"
        P = f"WidthOK {copies} {cap} {den}"
        lines = []
        lines.append("import Fresh.TailWidthCert")
        lines.extend(imports)
        lines.append("")
        lines.append(f"namespace {ns}")
        lines.append("open Fresh.TailStrip49 Fresh.TailWidthCert")
        lines.append("set_option maxRecDepth 100000")
        lines.append("set_option maxHeartbeats 0")
        lines.append("")
        thm = f"{which}_slice{a:02d}"
        lines.append(f"theorem {thm} : ∀ t ∈ rootTuples {a}, {P} (rootOf t) := by")
        if len(chunks) == 1:
            lines.append(f"  exact wslice_of_seg (wseg_of_chunk (by decide) (by decide) "
                         f"{chunks[0]['thm']}) (by decide +kernel)")
        else:
            start = 0
            prev = None
            for idx, c in enumerate(chunks):
                start_next = start + c["count"]
                if idx == 0:
                    lines.append(f"  have h0 : WSeg ({P}) {a} 0 {start_next} := "
                                 f"wseg_of_chunk (by decide) (by decide) {c['thm']}")
                    prev = "h0"
                else:
                    cur = f"h{idx}"
                    lines.append(f"  have {cur} : WSeg ({P}) {a} 0 {start_next} := "
                                 f"wseg_join {prev} (wseg_of_chunk (by decide) (by decide) "
                                 f"{c['thm']}) rfl")
                    prev = cur
                start = start_next
            lines.append(f"  exact wslice_of_seg {prev} (by decide +kernel)")
        lines.append("")
        lines.append(f"#print axioms {thm}")
        lines.append("")
        lines.append(f"end {ns}")
        with open(os.path.join(outdir, f"Slice{a:02d}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")
        print(f"{which} slice {a}: {len(chunks)} chunks, {m['roots']} roots, "
              f"{m['total_leaves']} leaves")
    if missing:
        print(f"MISSING/FAILED slices for {which}: {missing}")
        sys.exit(1)
    print(f"{which}: {total_chunks} chunks total")


if __name__ == "__main__":
    main()
