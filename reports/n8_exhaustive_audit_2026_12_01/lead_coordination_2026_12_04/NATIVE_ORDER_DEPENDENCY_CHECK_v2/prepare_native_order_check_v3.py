#!/usr/bin/env python3
"""Plan and, only with an explicit reviewed-plan hash, replay Fresh dependencies only."""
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
RECEIPT = HERE / "NEWdependency_replay_v3.json"
METADATA = HERE / "module_metadata_v3"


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
    target_hash_before = sha(TARGET)
    if target_hash_before != EXPECTED_TARGET_SHA:
        raise RuntimeError("report source hash changed")
    old_output_hashes = {r["module"]: r["output_sha256"]
                         for r in plan["module_records"]
                         if r["disposition"] == "reuse_checked_old_output"}
    manifest_hash = sha(MANIFEST)
    trust_hash = sha(TRUST)
    OUTPUT.mkdir(parents=True, exist_ok=False)
    LOGS.mkdir(parents=True, exist_ok=False)
    METADATA.mkdir(parents=True, exist_ok=False)
    staged_reused_outputs: dict[str, dict] = {}
    for row in plan["module_records"]:
        if row["disposition"] != "reuse_checked_old_output":
            continue
        module = row["module"]
        original = Path(row["old_output_path"])
        staged = output_path(OUTPUT, module)
        expected = row["output_sha256"]
        if not original.is_file() or sha(original) != expected:
            raise RuntimeError(f"validated old output changed before staging: {module}")
        staged.parent.mkdir(parents=True, exist_ok=True)
        if staged.exists() or staged.is_symlink():
            raise FileExistsError(f"staged destination already exists: {staged}")
        staged.symlink_to(original)
        if not staged.is_file() or sha(staged) != expected or staged.resolve() != original.resolve():
            raise RuntimeError(f"staged symlink validation failed: {module}")
        staged_reused_outputs[module] = {
            "module": module, "original_path": str(original),
            "staged_path": str(staged), "output_sha256": expected,
        }
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(OUTPUT), *state["external_paths"]])
    lean = Path(trust["lean_binary"])
    rows = {r["module"]: r for r in plan["module_records"]}
    new_records: dict[str, dict] = {}
    reused_records: dict[str, dict] = {}

    def selected_dependency_hash(dep: str) -> str:
        row = rows[dep]
        if row["disposition"] == "reuse_checked_old_output":
            path = output_path(OUTPUT, dep)
            original = Path(row["old_output_path"])
            expected = row["output_sha256"]
            if not original.is_file() or sha(original) != expected:
                raise RuntimeError(f"original checked dependency output changed: {dep}")
            if not path.is_symlink() or path.resolve() != original.resolve():
                raise RuntimeError(f"staged dependency is not the expected symlink: {dep}")
        else:
            path = output_path(OUTPUT, dep)
            prior = new_records.get(dep)
            if prior is None:
                raise RuntimeError(f"dependency not yet built in topological order: {dep}")
            expected = prior["output_sha256"]
        if not path.is_file() or sha(path) != expected:
            raise RuntimeError(f"dependency output missing or hash mismatch: {dep}: {path}")
        return expected

    for row in plan["module_records"]:
        module = row["module"]
        src = Path(row["source_path"])
        source_hash = row["source_sha256"]
        direct_fresh = row["direct_fresh_imports"]
        dependency_hashes = {dep: selected_dependency_hash(dep) for dep in direct_fresh}
        if row["disposition"] == "reuse_checked_old_output":
            reused_records[module] = {
                "module": module, "source_path": str(src), "source_sha256": source_hash,
                "output_path": row["old_output_path"], "output_sha256": row["output_sha256"],
                "dependency_output_hashes": dependency_hashes,
                "reuse_basis": "v3 checked record plus source/output/direct-dependency hash match",
            }
            continue

        out = output_path(OUTPUT, module)
        out.parent.mkdir(parents=True, exist_ok=True)
        log = LOGS / (module.replace(".", "_") + ".log")
        meta = METADATA / (module.replace(".", "_") + ".json")
        if log.exists() != meta.exists():
            raise RuntimeError(f"partial prior evidence for {module}; preserve it and use a new versioned directory")
        if log.exists() and meta.exists():
            prior = json.loads(meta.read_text())
            if (prior.get("status") != "passed" or prior.get("module") != module or
                    prior.get("source_sha256") != source_hash or not out.is_file() or
                    sha(out) != prior.get("output_sha256") or
                    prior.get("dependency_output_hashes") != dependency_hashes or
                    sha(log) != prior.get("log_sha256")):
                raise RuntimeError(f"prior per-module evidence does not validate for {module}")
            new_records[module] = prior
            print(f"PASS verified-existing {module} {prior['output_sha256']}", flush=True)
            continue
        if out.exists():
            raise RuntimeError(f"output exists without its exclusive evidence files: {module}")

        print(f"START {module}", flush=True)
        started = time.monotonic()
        with log.open("x") as stream:
            try:
                code = subprocess.run([str(lean), str(src), "-o", str(out)], cwd=SOURCE_ROOT, env=env,
                                      stdout=stream, stderr=subprocess.STDOUT, timeout=180).returncode
            except subprocess.TimeoutExpired:
                code = "timeout"
        elapsed = time.monotonic() - started
        if sha(src) != source_hash:
            raise RuntimeError(f"source changed during compile: {src}")
        log_hash = sha(log)
        success = code == 0 and out.is_file()
        meta_record = {
            "kind": "native_order_dependency_module_v2", "status": "passed" if success else "failed",
            "module": module, "source_path": str(src), "source_sha256": source_hash,
            "output_path": str(out), "output_sha256": sha(out) if out.is_file() else None,
            "dependency_output_hashes": dependency_hashes,
            "log_path": str(log), "log_sha256": log_hash, "exit_code": code,
            "elapsed_seconds": elapsed, "timeout_seconds": 180,
        }
        with meta.open("x") as stream:
            json.dump(meta_record, stream, indent=2)
            stream.write("\n")
        if not success:
            raise RuntimeError(f"first compile failure: {module}; code={code}; log={log}")
        new_records[module] = meta_record
        print(f"PASS {module} {meta_record['output_sha256']}", flush=True)

    for module, expected in source_before.items():
        if sha(source_path(module)) != expected:
            raise RuntimeError(f"source hash changed after replay: {module}")
    for module, expected in old_output_hashes.items():
        if sha(output_path(OLD_BUILD, module)) != expected:
            raise RuntimeError(f"reused canonical output changed: {module}")
        staged = output_path(OUTPUT, module)
        if not staged.is_symlink() or staged.resolve() != output_path(OLD_BUILD, module).resolve() or sha(staged) != expected:
            raise RuntimeError(f"staged reused output changed: {module}")
    if sha(TARGET) != target_hash_before or sha(TARGET) != EXPECTED_TARGET_SHA:
        raise RuntimeError("report source changed during dependency replay")
    if sha(MANIFEST) != manifest_hash or sha(TRUST) != trust_hash:
        raise RuntimeError("read-only replay ledger/trust file changed")
    load_trust()  # Recheck compiler, Lake manifest, and every pinned package revision.
    receipt = {
        "kind": "native_order_dependency_replay_v2",
        "status": "passed",
        "scope": "DEPENDENCIES_ONLY",
        "target_source": str(TARGET), "target_source_sha256": sha(TARGET),
        "target_compiled": False, "target_output": None,
        "plan_path": str(PLAN), "plan_sha256": sha(PLAN),
        "canonical_dependencies": reused_records,
        "staged_reused_outputs": staged_reused_outputs,
        "new_dependencies": new_records,
        "canonical_manifest_unchanged": True,
        "manifest_sha256_before_after": manifest_hash,
        "trust_record_sha256_before_after": trust_hash,
        "all_source_hashes_before_after": source_before,
        "external_trust_boundary": plan["external_trust_boundary"],
        "trust_record_path": str(TRUST),
    }
    with RECEIPT.open("x") as stream:
        json.dump(receipt, stream, indent=2)
        stream.write("\n")


parser = argparse.ArgumentParser()
parser.add_argument("command", choices=["plan", "build-dependencies"])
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
elif args.command == "build-dependencies":
    if not args.reviewed_plan_sha:
        raise SystemExit("build-dependencies requires --reviewed-plan-sha from the reviewed plan")
    do_build(args.reviewed_plan_sha)
