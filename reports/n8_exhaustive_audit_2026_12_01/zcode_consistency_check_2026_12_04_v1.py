"""Read-only consistency check for the n=8 report workflow (2026-12-04).

This is the W01 acceptance check of WORKFLOW_STRUCTURAL_AUDIT_2026_12_04_v1: exactly one active controller,
one accepted frontier, no obsolete active task version, and no live instruction to both wait and refill.
It reads ZCODE_CURRENT_RUN.json, ACTIVE_WORKFLOW.json and CURRENT_STATE.json and writes nothing.

  python3 reports/n8_exhaustive_audit_2026_12_01/zcode_consistency_check_2026_12_04_v1.py
Exit 0 when consistent, 1 otherwise. The report is JSON on stdout.
"""
from pathlib import Path
import json, re, sys

AUDIT = Path("/Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01")
STALE = re.compile(r"WAIT for owner|Suspended during wind|drained_no_refill|user_requested_pause|no new process|no automatic slot refill|Continuation disabled", re.I)
OBSOLETE_TASK = re.compile(r"suspended|uncompiled|pending_check", re.I)

run = json.loads((AUDIT / "ZCODE_CURRENT_RUN.json").read_text())
aw = json.loads((AUDIT / "ACTIVE_WORKFLOW.json").read_text())
cs = json.loads((AUDIT / "CURRENT_STATE.json").read_text())
fr = run["frontier"]["common_import"]
tag = fr.lower()
checks = {}

controllers = {"run_record": run["controller_id"], "active_workflow": aw["controller"], "current_state": cs["active_workflow"].get("controller")}
checks["one_active_controller"] = {"ok": len(set(controllers.values())) == 1, "seen": controllers}

frontier = {"run_record": fr,
            "current_state.native_mechanism_phase": cs["native_mechanism_phase"]["current_common_import"].split(".")[0],
            "current_state.zcode_root": cs["zcode_root_2026_12_04"]["frontier"]["last_integrated_common_import"],
            "active_workflow.zcode_root": aw["zcode_root_2026_12_04"]["frontier"]["last_integrated_common_import"]}
frontier_ok = set(frontier.values()) == {fr}
statuses = {"active_workflow": aw["status"], "current_state": cs["status"]}
frontier_ok &= all(tag in s.lower() for s in statuses.values()) and len(set(statuses.values())) == 1
checks["one_accepted_frontier"] = {"ok": frontier_ok, "frontier": frontier, "statuses": statuses}

live_text = {"active_workflow.resume_sequence": aw.get("resume_sequence"),
             "active_workflow.external_worker_poll_policy": aw.get("external_worker_poll_policy"),
             "active_workflow.execution": aw.get("execution"),
             "active_workflow.objective": aw.get("objective"),
             "current_state.active_workflow": cs["active_workflow"],
             "current_state.status": cs.get("status"),
             "current_state.next": cs.get("next"),
             "current_state.controlling_scope": cs.get("controlling_scope")}
hits = {k: sorted({m.group(0) for m in STALE.finditer(json.dumps(v))}) for k, v in live_text.items() if v is not None}
hits = {k: v for k, v in hits.items() if v}
checks["no_live_wait_instruction"] = {"ok": not hits, "stale_phrases": hits}

wd = cs.get("winddown_2026_12_04", {})
scoped = bool(wd.get("applies_to")) and wd.get("superseded_for_new_work_by") == run["controller_id"]
checks["winddown_block_scoped"] = {"ok": scoped, "applies_to": wd.get("applies_to"), "superseded_for_new_work_by": wd.get("superseded_for_new_work_by")}

queue_len = len(aw.get("suspended_resume_queue", []))
obsolete = [t.get("id") for t in aw.get("tasks", []) if OBSOLETE_TASK.search(str(t.get("status", "")))]
checks["no_obsolete_actionable_task"] = {"ok": queue_len == 0 and not obsolete, "suspended_queue_length": queue_len, "rows_with_obsolete_status": obsolete}

authority = {k: v for k, v in (("active_workflow", aw.get("current_run_authority")), ("current_state", cs.get("current_run_authority")))}
checks["ledgers_point_at_run_record"] = {"ok": all(v.endswith("ZCODE_CURRENT_RUN.json") for v in authority.values()), "pointers": authority}

ok = all(c["ok"] for c in checks.values())
print(json.dumps({"consistent": ok, "generation": run["generation"], "checks": checks}, indent=1))
sys.exit(0 if ok else 1)
