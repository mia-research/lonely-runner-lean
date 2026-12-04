#!/usr/bin/env python3
"""Plan and, only with an explicit reviewed-plan hash, replay one report module."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]  # /Users/trentpalelei/Desktop/Math Ex
AUDIT = ROOT / "reports/n8_exhaustive_audit_2026_12_01"
SOURCE_ROOT = ROOT / "LonelyRunnerFresh"
TARGET = AUDIT / "native_mechanism_phase_2026_12_02/TailNativeCommensurabilityReductionV1.lean"
EXPECTED_TARGET_SHA = "17ba7c1963af4219e813ea4dc36b12f053957489e408b3d14a936b276d54f551"
MANIFEST = AUDIT / "fresh_isolated_replay_v3.json"
TRUST = AUDIT / "external_trust_boundary_v1.json"
OLD_BUILD = AUDIT / "isolated_build"
OUTPUT = HERE / "isolated_build"
LOGS = HERE / "isolated_logs"
PLAN = HERE / "dependency_plan_v1.json"
RECEIPT = HERE / "replay_record_v1.json"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_path(module: str) -> Path:
    return SOURCE_ROOT / (module.replace(".", "/") + ".lean")


def output_path(root: Path, module: str) -> Path:
    return root / (module.replace(".", "/") + ".olean")


def imports(path: Path) -> list[str]:
    result: list[str] = []
    for line in path.read_text().splitlines():
        if line.startswith("import "):
            result.extend(line[7:].split())
    return result


def load_trust() -> tuple[dict, dict]:
    state = json.loads(MANIFEST.read_text())
    trust = json.loads(TRUST.read_text())
    lean = Path(trust["lean_binary"])
    assert sha(lean) == trust["lean_binary_sha256"], "Lean binary hash changed"
    assert sha(ROOT / "LonelyRunner/lake-manifest.json") == trust["lake_manifest_sha256"], "Lake manifest hash changed"
    for pkg in trust["package_pins"]["packages"]:
        pkgdir = ROOT / "LonelyRunner/.lake/packages" / pkg["name"]
        rev = subprocess.check_output(["git", "-C", str(pkgdir), "rev-parse", "HEAD"], text=True).strip()
        assert rev == pkg["rev"], f"package pin changed: {pkg['name']}"
    return state, trust


def build_plan() -> dict:
    state, trust = load_trust()
    assert sha(TARGET) == EXPECTED_TARGET_SHA, "report source hash mismatch"
    modules = state["modules"]
    order: list[str] = []
    seen: set[str] = set()
    external: list[dict] = []

    def visit(module: str) -> None:
        if module in seen:
            return
        seen.add(module)
        path = source_path(module)
        if not path.is_file():
            raise FileNotFoundError(f"missing Fresh source for import {module}: {path}")
        module_imports = imports(path)
        for dep in module_imports:
            if dep.startswith("Fresh."):
                visit(dep)
            elif dep == "Mathlib" or dep.startswith("Mathlib."):
                external.append({"from": module, "import": dep, "trust": "Mathlib package pinned by external_trust_boundary_v1"})
            else:
                raise RuntimeError(f"unexpected non-Fresh namespace in {module}: {dep}")
        order.append(module)

    for dep in imports(TARGET):
        if dep.startswith("Fresh."):
            visit(dep)
        elif dep == "Mathlib" or dep.startswith("Mathlib."):
            external.append({"from": TARGET.name, "import": dep, "trust": "Mathlib package pinned by external_trust_boundary_v1"})
        else:
            raise RuntimeError(f"unexpected non-Fresh namespace in report target: {dep}")

    # Classify old artifacts only when source, output, direct dependency map,
    # and each dependency's own validated output all agree.
    classifications: dict[str, dict] = {}
    for module in order:
        src = source_path(module)
        source_hash = sha(src)
        rec = modules.get(module)
        direct_fresh = {d for d in imports(src) if d.startswith("Fresh.")}
        reusable = bool(rec and rec.get("status") == "checked")
        old_out = output_path(OLD_BUILD, module)
        if reusable:
            reusable = rec.get("source_sha256") == source_hash and old_out.is_file() and sha(old_out) == rec.get("output_sha256")
            declared = rec.get("dependency_output_hashes", {})
            reusable = reusable and set(declared) == direct_fresh
            if reusable:
                for dep in direct_fresh:
                    dep_rec = classifications.get(dep)
                    actual_dep_hash = (dep_rec or {}).get("output_sha256")
                    reusable = reusable and actual_dep_hash == declared[dep]
        classifications[module] = {
            "module": module,
            "source_path": str(src),
            "source_sha256": source_hash,
            "old_status": rec.get("status") if rec else None,
            "disposition": "reuse_checked_old_output" if reusable else "compile_to_new_output",
            "old_output_path": str(old_out) if reusable else None,
            "output_sha256": rec.get("output_sha256") if reusable else None,
            "direct_fresh_imports": sorted(direct_fresh),
        }

    result = {
        "kind": "native_order_dependency_plan_v1",
        "status": "plan_only_not_compiled",
        "target": str(TARGET),
        "target_sha256": sha(TARGET),
        "target_expected_sha256": EXPECTED_TARGET_SHA,
        "source_root": str(SOURCE_ROOT),
        "topological_fresh_modules": order,
        "fresh_module_count": len(order),
        "reuse_count": sum(x["disposition"] == "reuse_checked_old_output" for x in classifications.values()),
        "new_compile_count": sum(x["disposition"] == "compile_to_new_output" for x in classifications.values()),
        "module_records": [classifications[m] for m in order],
        "external_imports": external,
        "external_trust_boundary": {
            "record": str(TRUST),
            "lean_binary_sha256": trust["lean_binary_sha256"],
            "lake_manifest_sha256": trust["lake_manifest_sha256"],
            "package_revisions": {x["name"]: x["rev"] for x in trust["package_pins"]["packages"]},
            "external_paths": state["external_paths"],
            "boundary_note": trust.get("boundary"),
        },
        "input_ledgers": {
            "fresh_isolated_replay_v3_sha256": sha(MANIFEST),
            "external_trust_boundary_v1_sha256": sha(TRUST),
        },
        "source_hashes_before": {m: classifications[m]["source_sha256"] for m in order},
        "canonical_manifest_changed": False,
        "build_performed": False,
    }
    return result


def do_build(reviewed_plan_sha: str) -> None:
    plan = build_plan()
    if not PLAN.is_file() or json.loads(PLAN.read_text()) != plan:
        raise RuntimeError("saved plan differs from current source/ledger state; regenerate and review plan")
    if sha(PLAN) != reviewed_plan_sha:
        raise RuntimeError("reviewed plan SHA mismatch")
    state, trust = load_trust()
    source_before = dict(plan["source_hashes_before"])
    old_output_hashes = {
        r["module"]: r["output_sha256"]
        for r in plan["module_records"] if r["disposition"] == "reuse_checked_old_output"
    }
    manifest_hash = sha(MANIFEST)
    trust_hash = sha(TRUST)
    OUTPUT.mkdir(parents=True, exist_ok=False)
    LOGS.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OUTPUT), str(OLD_BUILD), *state["external_paths"]])
    lean = Path(trust["lean_binary"])
    records: dict[str, dict] = {}

    def run_one(module: str, src: Path, out: Path, imports_expected: list[str]) -> None:
        out.parent.mkdir(parents=True, exist_ok=True)
        log = LOGS / (module.replace(".", "_") + ".log")
        if out.exists() or log.exists():
            raise FileExistsError(f"refusing to overwrite {out} or {log}")
        src_hash = sha(src)
        started = time.monotonic()
        with log.open("x") as stream:
            code = subprocess.run([str(lean), str(src), "-o", str(out)], cwd=SOURCE_ROOT, env=env,
                                  stdout=stream, stderr=subprocess.STDOUT, timeout=180).returncode
        elapsed = time.monotonic() - started
        if sha(src) != src_hash:
            raise RuntimeError(f"source changed during compile: {src}")
        if code != 0:
            raise RuntimeError(f"first compile failure: {module}; log={log}; exit={code}")
        records[module] = {
            "source_path": str(src), "source_sha256": src_hash,
            "output_path": str(out), "output_sha256": sha(out),
            "log_path": str(log), "log_sha256": sha(log), "exit_code": code,
            "elapsed_seconds": elapsed, "direct_imports": imports_expected,
        }

    for row in plan["module_records"]:
        if row["disposition"] == "compile_to_new_output":
            run_one(row["module"], Path(row["source_path"]), output_path(OUTPUT, row["module"]),
                    imports(Path(row["source_path"])))

    root_name = "N8Review.TailNativeCommensurabilityReductionV1"
    root_out = output_path(OUTPUT, root_name)
    run_one(root_name, TARGET, root_out, imports(TARGET))

    for module, expected in source_before.items():
        if sha(source_path(module)) != expected:
            raise RuntimeError(f"source hash changed after replay: {module}")
    for module, expected in old_output_hashes.items():
        if sha(output_path(OLD_BUILD, module)) != expected:
            raise RuntimeError(f"reused canonical output changed: {module}")
    if sha(MANIFEST) != manifest_hash or sha(TRUST) != trust_hash:
        raise RuntimeError("read-only replay ledger/trust file changed")
    RECEIPT.write_text(json.dumps({
        "kind": "native_order_dependency_replay_v1",
        "status": "passed", "plan_sha256": sha(PLAN),
        "target_source_sha256": sha(TARGET), "target_output": records[root_name],
        "canonical_dependencies": [r for r in plan["module_records"] if r["disposition"] == "reuse_checked_old_output"],
        "new_dependencies": list(records.values()),
        "canonical_manifest_unchanged": True,
        "external_trust_boundary": plan["external_trust_boundary"],
        "trust_record_path": str(TRUST),
    }, indent=2) + "\n")


parser = argparse.ArgumentParser()
parser.add_argument("command", choices=["plan", "build"])
parser.add_argument("--reviewed-plan-sha", help="required for build; hash reviewed by root")
args = parser.parse_args()
if args.command == "plan":
    plan = build_plan()
    plan_text = json.dumps(plan, indent=2) + "\n"
    if PLAN.exists():
        if PLAN.read_text() != plan_text:
            raise SystemExit("existing plan differs; preserve it and use a new versioned directory")
    else:
        PLAN.write_text(plan_text)
    print(json.dumps({k: plan[k] for k in ("status", "target_sha256", "fresh_module_count", "reuse_count", "new_compile_count")}, indent=2))
    print(f"plan={PLAN}")
elif args.command == "build":
    if not args.reviewed_plan_sha:
        raise SystemExit("build requires --reviewed-plan-sha from the reviewed plan")
    do_build(args.reviewed_plan_sha)
