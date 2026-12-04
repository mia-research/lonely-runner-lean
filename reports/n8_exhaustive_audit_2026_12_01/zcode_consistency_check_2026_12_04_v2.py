"""Read-only consistency check for the n=8 report workflow (v2, 2026-12-04).

This is the W01 acceptance check of WORKFLOW_STRUCTURAL_AUDIT_2026_12_04_v1: exactly one active controller,
one accepted frontier, no obsolete active task version, and no live instruction to both wait and refill.
It reads ZCODE_CURRENT_RUN.json, ACTIVE_WORKFLOW.json and CURRENT_STATE.json and writes nothing.

Why v2: v1 looked for the frontier's full name inside the status strings, which say `common44`, so its frontier
check could never pass. v2 derives that tag from the frontier's number and accepts overlays, so it can be run
against earlier snapshots as fixtures.

  python3 reports/n8_exhaustive_audit_2026_12_01/zcode_consistency_check_2026_12_04_v2.py
      [--overlay NAME=PATH ...]      NAME is one of ZCODE_CURRENT_RUN, ACTIVE_WORKFLOW, CURRENT_STATE;
                                     PATH NONE stands for an absent file
Exit 0 when consistent, 1 otherwise. The report is JSON on stdout.
"""
from pathlib import Path
import argparse, json, re, sys

AUDIT = Path("/Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01")
STALE = re.compile(r"WAIT for owner|Suspended during wind|drained_no_refill|user_requested_pause|no new process|no automatic slot refill|Continuation disabled", re.I)
OBSOLETE_TASK = re.compile(r"suspended|uncompiled|pending_check", re.I)
FILES = {"ZCODE_CURRENT_RUN": "ZCODE_CURRENT_RUN.json", "ACTIVE_WORKFLOW": "ACTIVE_WORKFLOW.json", "CURRENT_STATE": "CURRENT_STATE.json"}

ap = argparse.ArgumentParser()
ap.add_argument("--overlay", action="append", default=[])
args = ap.parse_args()
paths = {k: AUDIT / v for k, v in FILES.items()}
for item in args.overlay:
    name, _, path = item.partition("=")
    assert name in paths, f"unknown overlay {name}"
    paths[name] = None if path == "NONE" else Path(path)
load = lambda k: json.loads(paths[k].read_text()) if paths[k] is not None and paths[k].exists() else None

run, aw, cs = (load(k) for k in FILES)
if run is None:
    print(json.dumps({"consistent": False, "reason": "no authoritative run record (ZCODE_CURRENT_RUN.json absent or overlaid with NONE)"}))
    sys.exit(1)
fr = run["frontier"]["common_import"]
number = re.search(r"V(\d+)$", fr)
tag = f"common{number.group(1)}" if number else fr.lower()
checks = {}

controllers = {"run_record": run["controller_id"], "active_workflow": aw["controller"], "current_state": cs["active_workflow"].get("controller")}
checks["one_active_controller"] = {"ok": len(set(controllers.values())) == 1, "seen": controllers}

frontier = {"run_record": fr,
            "current_state.native_mechanism_phase": cs["native_mechanism_phase"]["current_common_import"].split(".")[0],
            "current_state.zcode_root": cs["zcode_root_2026_12_04"]["frontier"]["last_integrated_common_import"],
            "active_workflow.zcode_root": aw["zcode_root_2026_12_04"]["frontier"]["last_integrated_common_import"]}
statuses = {"active_workflow": aw["status"], "current_state": cs["status"]}
frontier_ok = set(frontier.values()) == {fr} and all(tag in s.lower() for s in statuses.values()) and len(set(statuses.values())) == 1
checks["one_accepted_frontier"] = {"ok": frontier_ok, "frontier": frontier, "statuses": statuses, "status_tag_expected": tag}

live_text = {"active_workflow.resume_sequence": aw.get("resume_sequence"),
             "active_workflow.external_worker_poll_policy": aw.get("external_worker_poll_policy"),
             "active_workflow.execution": aw.get("execution"),
             "active_workflow.objective": aw.get("objective"),
             "current_state.active_workflow": cs["active_workflow"],
             "current_state.status": cs.get("status"),
             "current_state.next": cs.get("next"),
             "current_state.controlling_scope": cs.get("controlling_scope")}
hits = {}
for k, v in live_text.items():
    if v is not None:
        found = sorted({m.group(0) for m in STALE.finditer(json.dumps(v))})
        if found:
            hits[k] = found
checks["no_live_wait_instruction"] = {"ok": not hits, "stale_phrases": hits}

wd = cs.get("winddown_2026_12_04", {})
scoped = bool(wd.get("applies_to")) and wd.get("superseded_for_new_work_by") == run["controller_id"]
checks["winddown_block_scoped"] = {"ok": scoped, "applies_to": wd.get("applies_to"), "superseded_for_new_work_by": wd.get("superseded_for_new_work_by")}

misspelled = sorted(k for k in cs if k.startswith("windown") or (k.startswith("winddow") and k != "winddown_2026_12_04"))
checks["no_misspelled_winddown_key"] = {"ok": not misspelled, "keys": misspelled}

queue_len = len(aw.get("suspended_resume_queue", []))
obsolete = [t.get("id") for t in aw.get("tasks", []) if OBSOLETE_TASK.search(str(t.get("status", "")))]
checks["no_obsolete_actionable_task"] = {"ok": queue_len == 0 and not obsolete, "suspended_queue_length": queue_len, "rows_with_obsolete_status": obsolete}

authority = {"active_workflow": aw.get("current_run_authority"), "current_state": cs.get("current_run_authority")}
checks["ledgers_point_at_run_record"] = {"ok": all(isinstance(v, str) and v.endswith("ZCODE_CURRENT_RUN.json") for v in authority.values()), "pointers": authority}

ok = all(c["ok"] for c in checks.values())
print(json.dumps({"consistent": ok, "generation": run["generation"], "failed_checks": [k for k, c in checks.items() if not c["ok"]], "checks": checks}, indent=1))
sys.exit(0 if ok else 1)
