"""ZCode root serial check queue (2026-12-04 resumption).

Runs the canonical checker `check_native_module_v1.py` on never-checked modules, one at a
time, in a dependency-aware order. Each dependency chain stops at its first failure; other
chains continue. Writes no proof data; the checker itself creates the report-only
.olean/.check_v1.log/.check_v1.json triple for each module it reaches. A module whose chain
head failed is reported SKIPPED and left untouched (no files created).
"""
from pathlib import Path
import hashlib, json, re, subprocess, sys, time

ROOT = Path("/Users/trentpalelei/Desktop/Math Ex")
AUDIT = ROOT / "reports/n8_exhaustive_audit_2026_12_01"
HERE = AUDIT / "native_mechanism_phase_2026_12_02"
CHECKER = HERE / "check_native_module_v1.py"
OUT = AUDIT / "ZCODE_ROOT_CHECK_QUEUE_2026_12_04_v1.json"
STD = {"propext", "Classical.choice", "Quot.sound"}
TIMEOUT = "180"

# (module, requires) — `requires` must have exited 0 in this run for the module to be attempted.
QUEUE = [
    ("TailFreshOutsiderYClearMActiveNDec4V3", None),
    ("Root50BPhaseWindowsDec4V10", None),
    ("Root50XActualSelectorDec4V10", None),
    ("ZCodeTailKAnchorAfterDec4V1", None),
    ("ClaudeTailNativeRecaptureMapDec4CoreV1", None),
    ("ClaudeTailNativeRecaptureMapDec4JoinV1", "ClaudeTailNativeRecaptureMapDec4CoreV1"),
    ("ClaudeTailAfterXFastReturnDec4CoreV1", "ClaudeTailNativeRecaptureMapDec4JoinV1"),
    ("ClaudeTailAfterXFastReturnDec4JoinV1", "ClaudeTailAfterXFastReturnDec4CoreV1"),
    ("TailFreshOutsiderYClearMActiveNRawJoinDec4V3", "TailFreshOutsiderYClearMActiveNDec4V3"),
]

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()


def declarations(src):
    names = []
    for line in src.splitlines():
        m = re.match(r"\s*(?:private\s+|protected\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.!?]*)", line)
        if m:
            names.append(m.group(1).split(".")[-1])
    return names


def main():
    assert not OUT.exists(), f"refusing to overwrite {OUT}"
    results = {}
    ok = {}
    for mod, req in QUEUE:
        src, log, olean, rec = (HERE / f"{mod}{ext}" for ext in (".lean", ".check_v1.log", ".olean", ".check_v1.json"))
        if req is not None and not ok.get(req):
            results[mod] = {"status": "SKIPPED", "reason": f"chain predecessor {req} did not pass"}
            print(f"SKIP  {mod}  (needs {req})", flush=True)
            continue
        if not src.exists():
            results[mod] = {"status": "MISSING_SOURCE"}
            print(f"MISS  {mod}", flush=True)
            continue
        if log.exists() or olean.exists() or rec.exists():
            results[mod] = {"status": "REFUSED", "reason": "log/olean/record already exists"}
            print(f"REFUSE {mod} (output files already exist)", flush=True)
            continue
        before = sha(src)
        started = time.time()
        proc = subprocess.run([sys.executable, str(CHECKER), mod, "--timeout", TIMEOUT],
                              cwd=str(ROOT), capture_output=True, text=True)
        results[mod] = {"source_sha256": before, "source_unchanged": sha(src) == before}
        if not rec.exists():
            results[mod].update(status="CHECKER_ABORTED", returncode=proc.returncode,
                                stderr_tail=proc.stderr[-3000:])
            print(f"ABORT {mod} rc={proc.returncode}\n{proc.stderr[-1500:]}", flush=True)
            continue
        r = json.loads(rec.read_text())
        text = log.read_text(errors="replace")
        ax = r.get("axiom_rows", [])
        nonstd = sorted({a.strip() for _, a in ax} - STD)
        declared = declarations(src.read_text())
        printed = {n.split(".")[-1] for n, _ in ax}
        unprinted = [d for d in declared if d not in printed]
        errors = [l.split("/")[-1] for l in text.splitlines() if ": error:" in l]
        results[mod].update(
            status="PASS" if r["exit_code"] == 0 and not nonstd and not unprinted else "FAIL",
            exit_code=r["exit_code"], elapsed_seconds=round(r["elapsed_seconds"], 1),
            axiom_rows=len(ax), declarations=len(declared), unprinted_declarations=unprinted,
            nonstandard_axioms=nonstd, errors=errors,
            output_sha256=r["output_sha256"], log_sha256=r["log_sha256"], record_sha256=sha(rec),
            wall_seconds=round(time.time() - started, 1),
        )
        ok[mod] = results[mod]["status"] == "PASS"
        e = results[mod]
        print(f"{e['status']:5} {mod}  exit={e['exit_code']} {e['elapsed_seconds']}s  axioms={e['axiom_rows']}/{e['declarations']} decls"
              f"  nonstd={e['nonstandard_axioms']}  errors={len(e['errors'])}  unprinted={e['unprinted_declarations']}", flush=True)
        for err in e["errors"][:12]:
            print(f"        {err[:300]}", flush=True)
    OUT.write_text(json.dumps({"created_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                               "runner": Path(__file__).name, "runner_sha256": sha(__file__),
                               "timeout_seconds": int(TIMEOUT), "results": results}, indent=1) + "\n")
    print(f"\nsummary written: {OUT.relative_to(ROOT)}", flush=True)
    print("PASS:", [m for m, e in results.items() if e["status"] == "PASS"], flush=True)
    print("NOT PASS:", [m for m, e in results.items() if e["status"] != "PASS"], flush=True)


if __name__ == "__main__":
    main()
