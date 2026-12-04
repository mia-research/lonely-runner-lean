"""ZCode root serial check runner (generic; 2026-12-04 resumption).

Usage (from the workspace root):
  python3 reports/n8_exhaustive_audit_2026_12_01/zcode_check_modules_2026_12_04_v1.py --tag TAG MOD[~PREREQ ...]

Runs the canonical checker `check_native_module_v1.py` on each MOD, one at a time, in the order
given. A token `MOD~PREREQ` is attempted only if PREREQ passed earlier in this run. The checker
itself creates each module's report-only .olean / .check_v1.log / .check_v1.json. A module is
touched only if none of those three files exists. Axiom sets are split on commas before
comparison with the three standard axioms (axiom strings span lines). The summary goes to
reports/n8_exhaustive_audit_2026_12_01/ZCODE_ROOT_CHECK_<TAG>.json and is refused if it exists.
"""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, sys, time

ROOT = Path("/Users/trentpalelei/Desktop/Math Ex")
AUDIT = ROOT / "reports/n8_exhaustive_audit_2026_12_01"
HERE = AUDIT / "native_mechanism_phase_2026_12_02"
CHECKER = HERE / "check_native_module_v1.py"
STD = {"propext", "Classical.choice", "Quot.sound"}
ERROR_RE = re.compile(r": error(\([^)]*\))?:")
DECL_RE = re.compile(r"\s*(?:private\s+|protected\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.!?]*)")

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--timeout", default="180")
    ap.add_argument("modules", nargs="+")
    args = ap.parse_args()
    out = AUDIT / f"ZCODE_ROOT_CHECK_{args.tag}.json"
    assert not out.exists(), f"refusing to overwrite {out}"
    results, passed = {}, {}
    for token in args.modules:
        mod, _, prereq = token.partition("~")
        src, log, olean, rec = (HERE / f"{mod}{ext}" for ext in (".lean", ".check_v1.log", ".olean", ".check_v1.json"))
        if prereq and not passed.get(prereq):
            results[mod] = {"status": "SKIPPED", "reason": f"prerequisite {prereq} did not pass"}
            print(f"SKIP   {mod}  (needs {prereq})", flush=True)
            continue
        if not src.exists():
            results[mod] = {"status": "MISSING_SOURCE"}
            print(f"MISS   {mod}", flush=True)
            continue
        if log.exists() or olean.exists() or rec.exists():
            results[mod] = {"status": "REFUSED", "reason": "check outputs already exist"}
            print(f"REFUSE {mod} (check outputs already exist)", flush=True)
            continue
        before, started = sha(src), time.time()
        proc = subprocess.run([sys.executable, str(CHECKER), mod, "--timeout", args.timeout],
                              cwd=str(ROOT), capture_output=True, text=True)
        entry = {"source_sha256": before, "source_unchanged": sha(src) == before}
        results[mod] = entry
        if not rec.exists():
            entry.update(status="CHECKER_ABORTED", returncode=proc.returncode, stderr_tail=proc.stderr[-3000:])
            print(f"ABORT  {mod} rc={proc.returncode}\n{proc.stderr[-1500:]}", flush=True)
            continue
        r = json.loads(rec.read_text())
        text = log.read_text(errors="replace")
        rows = r.get("axiom_rows", [])
        nonstd = sorted({x.strip() for _, a in rows for x in a.split(",") if x.strip()} - STD)
        declared = [m.group(1).split(".")[-1] for m in map(DECL_RE.match, src.read_text().splitlines()) if m]
        printed = {n.split(".")[-1] for n, _ in rows}
        unprinted = [d for d in declared if d not in printed]
        errors = [l.split("/")[-1] for l in text.splitlines() if ERROR_RE.search(l)]
        passed[mod] = r["exit_code"] == 0 and not nonstd and not unprinted and entry["source_unchanged"]
        entry.update(status="PASS" if passed[mod] else "FAIL", exit_code=r["exit_code"],
                     elapsed_seconds=round(r["elapsed_seconds"], 1), axiom_rows=len(rows), declarations=len(declared),
                     unprinted_declarations=unprinted, nonstandard_axioms=nonstd, errors=errors,
                     output_sha256=r["output_sha256"], log_sha256=r["log_sha256"], record_sha256=sha(rec),
                     wall_seconds=round(time.time() - started, 1))
        e = entry
        print(f"{e['status']:6} {mod}  exit={e['exit_code']} {e['elapsed_seconds']}s  axioms {e['axiom_rows']}/{e['declarations']} decls"
              f"  nonstd={e['nonstandard_axioms']}  errors={len(e['errors'])}  unprinted={e['unprinted_declarations']}", flush=True)
        for err in errors[:12]:
            print(f"       {err[:300]}", flush=True)
    out.write_text(json.dumps({"created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                               "runner": Path(__file__).name, "runner_sha256": sha(__file__), "timeout_seconds": int(args.timeout),
                               "results": results}, indent=1) + "\n")
    print(f"\nsummary: {out.relative_to(ROOT)}", flush=True)
    print("PASS:    ", [m for m, e in results.items() if e["status"] == "PASS"], flush=True)
    print("NOT PASS:", [m for m, e in results.items() if e["status"] != "PASS"], flush=True)


if __name__ == "__main__":
    main()
