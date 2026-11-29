"""Slice assembler for the width-check certificates (E984).

Reads the manifests emitted by extract_width_v1.py and writes, per check and
per slice a = 1..26, the slice-assembly file Fresh/TailW/<which>/SliceNN.lean:
the wseg_join chain over the chunk theorems, with oversized roots composed
from their cut subtrees via boxAtW_split / checkWCode_sound / wseg_one, ending in

    theorem <which>_sliceNN : ∀ t ∈ rootTuples a, WidthOK copies cap den (rootOf t)

Usage: python3 assemble_slices_v1.py <which>
"""

import json, os, sys
sys.set_int_max_str_digits(0)  # subtree codes exceed the 4300-digit default

FRESH = "/Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh"

WHICH = {
    "cap17":     (0, 17, 25),
    "cap51":     (0, 51, 64),
    "twofast":   (1, 17, 10),
    "threefast": (2, 17, 6),
}


def annotate(tree, files):
    """Attach file entries to leaf markers in DFS order (out[] order)."""
    counter = [0]

    def go(t):
        if t == "leaf":
            f = files[counter[0]]
            counter[0] += 1
            return ("file", f)
        _, lt, rt = t
        return ("split", go(lt), go(rt))

    return go(tree)


def compose_cut(tree, path, root, which):
    """Term producing WidthOK (boxAt (rootOf root) path) from the annotated cut tree."""
    plit = "[" + ", ".join("true" if x else "false" for x in path) + "]"
    if tree[0] == "file":
        f = tree[1]
        return (f"checkCode_sound_{which} 40 "
                f"(boxAt (rootOf ({root[0]}, {root[1]}, {root[2]}, {root[3]}, {root[4]})) "
                f"{plit}) {hex(f['code'])} {f['thm']}")
    _, lt, rt = tree
    plit = "[" + ", ".join("true" if x else "false" for x in path) + "]"
    return (f"boxAtW_split {plit} "
            f"(hl := {compose_cut(lt, path + [False], root, which)}) "
            f"(hr := {compose_cut(rt, path + [True], root, which)})")


def main():
    which = sys.argv[1]
    copies, cap, den = WHICH[which]
    outdir = os.path.join(FRESH, "Fresh", "TailW", which)
    total_units = 0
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
        if any(c.get("file") is None and c.get("kind") != "cut" for c in chunks):
            missing.append(a)
            continue
        total_units += len(chunks)
        imports = []
        for c in chunks:
            if c.get("kind") == "cut":
                imports += [f"import Fresh.TailW.{which}.{f['file'][:-5]}"
                            for f in c["files"]]
            else:
                imports.append(f"import Fresh.TailW.{which}.{c['file'][:-5]}")
        ns = f"Fresh.TailWidthCert.TailW.{which}"
        P = f"WidthOK {copies} {cap} {den}"
        lines = []
        lines.append("import Fresh.TailWidthCert")
        lines.extend(imports)
        lines.append("")
        lines.append(f"namespace {ns}")
        lines.append("open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert")
        lines.append("set_option maxRecDepth 100000")
        lines.append("set_option maxHeartbeats 0")
        lines.append("")
        thm = f"{which}_slice{a:02d}"
        lines.append(f"theorem {thm} : ∀ t ∈ rootTuples {a}, {P} (rootOf t) := by")
        steps = []
        start = 0
        prev = None
        idx = 0
        for c in chunks:
            start_next = start + c["count"]
            if c.get("kind") == "cut":
                comp = compose_cut(annotate(c["cut"], c["files"]), [], c["root"], which)
                r = c["root"]
                seg = (f"wseg_one (P := {P}) (a := {a}) (s := {c['start']}) "
                       f"(t := ({r[0]}, {r[1]}, {r[2]}, {r[3]}, {r[4]})) "
                       f"(by decide +kernel) ({comp})")
            else:
                seg = f"wseg_of_chunk (by decide) (by decide) {c['thm']}"
            if prev is None:
                steps.append(f"  have h{idx} : WSeg ({P}) {a} 0 {start_next} := {seg}")
            else:
                steps.append(f"  have h{idx} : WSeg ({P}) {a} 0 {start_next} := "
                             f"wseg_join {prev} ({seg}) rfl")
            prev = f"h{idx}"
            start = start_next
            idx += 1
        lines.extend(steps)
        lines.append(f"  exact wslice_of_seg {prev} (by decide +kernel)")
        lines.append("")
        lines.append(f"#print axioms {thm}")
        lines.append("")
        lines.append(f"end {ns}")
        with open(os.path.join(outdir, f"Slice{a:02d}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")
        ncut = sum(1 for c in chunks if c.get("kind") == "cut")
        print(f"{which} slice {a}: {len(chunks)} units ({ncut} cut roots), "
              f"{m['roots']} roots, {m['total_leaves']} leaves")
    if missing:
        print(f"MISSING/FAILED slices for {which}: {missing}")
        sys.exit(1)
    print(f"{which}: {total_units} units total")


if __name__ == "__main__":
    main()
