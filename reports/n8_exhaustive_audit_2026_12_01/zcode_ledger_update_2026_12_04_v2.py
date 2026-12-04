"""ZCode ledger updater v2 (2026-12-04): one authoritative current-run record, generation-checked publication.

Adopts W01 and the publication half of W04 of WORKFLOW_STRUCTURAL_AUDIT_2026_12_04_v1.
v1 (zcode_ledger_update_2026_12_04_v1.py) stays on disk; it wrote the same fact into two ledgers by hand.

Usage, from the workspace root:
  python3 reports/n8_exhaustive_audit_2026_12_01/zcode_ledger_update_2026_12_04_v2.py --tag TAG fragment.json

fragment.json keys (all optional except as stated):
  "expected_generation": int    the generation of ZCODE_CURRENT_RUN.json the fragment was built from
                                 (required once that file exists)
  "ZCODE_CURRENT_RUN": {...}    the new authoritative record; generation, timestamps and history are set here
  "ACTIVE_WORKFLOW": {...}      top-level keys of ACTIVE_WORKFLOW.json; `zcode_root_2026_12_04` is deep-merged,
                                 every other key replaces the ledger's value
  "CURRENT_STATE": {...}        the same for CURRENT_STATE.json

Steps:
  1. refuse if any snapshot <FILE>_BEFORE_ZCODE_<TAG>_2026_12_04.json already exists;
  2. refuse if the live record's generation differs from expected_generation (a stale builder cannot publish);
  3. refuse if the frontier in the new record and `native_mechanism_phase.current_common_import` of the
     CURRENT_STATE that would result disagree;
  4. snapshot each file that will change, byte for byte;
  5. write the new contents to temporary files, then rename them into place;
  6. render ZCODE_CURRENT_RUN_SHEET.md from the new record (a view; never edited by hand).
Run zcode_consistency_check_2026_12_04_v1.py afterwards. It is read-only.
"""
from pathlib import Path
import argparse, copy, datetime, json, os, shutil, sys

AUDIT = Path("/Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01")
REL = "reports/n8_exhaustive_audit_2026_12_01/"
LEDGERS = ("ACTIVE_WORKFLOW.json", "CURRENT_STATE.json")
RUN, SHEET = "ZCODE_CURRENT_RUN.json", "ZCODE_CURRENT_RUN_SHEET.md"
LIVE_KEY = "zcode_root_2026_12_04"


def deep_merge(base, extra):
    out = copy.deepcopy(base)
    for k, v in extra.items():
        out[k] = deep_merge(out[k], v) if isinstance(v, dict) and isinstance(out.get(k), dict) else copy.deepcopy(v)
    return out


def render_sheet(run):
    fr, act = run["frontier"], run["active_item"]
    list_ = lambda xs: ", ".join(xs) if xs else "none"
    own = run["owner_authorization_ref"]
    return "\n".join([
        f"# Current run sheet, n=8 report workflow",
        f"Generated from `{RUN}`, generation {run['generation']}, published {run['published_at_utc']} by tag `{run['published_by_tag']}`. Do not edit; regenerate from the record.", "",
        f"- Scope: {run['scope']}",
        f"- Controller: `{run['controller_id']}`, epoch `{run['controller_epoch']}` ({run['execution_provider']}).",
        f"- Owner authority: " + " | ".join(own),
        f"- Mode: {run['mode']}",
        f"- Wakeups: {run['wakeup_mechanism']}",
        f"- Last runtime observation: {run['last_runtime_observation']}",
        f"- Frontier: `{fr['common_import']}`, record `{fr['verification_record']}`. Goal complete: {fr['goal_complete']}. {fr['G1_G2']}.",
        f"- Active item: {act['item']}. State: {act['state']}",
        f"- Next: {act['next']}",
        f"- Running: {list_(run['running_run_ids'])}",
        f"- Ready packets: {list_(run['ready_packet_ids'])}",
        f"- Paused (no refill without owner direction): {list_(run['paused'])}",
        f"- Owed gates: " + " | ".join(run["review_gate_ids"]),
        f"- Owner decisions pending: " + " | ".join(run["owner_decisions_pending"]),
        f"- Historical controllers: " + " | ".join(f"{h['controller']}: {h['state']}" for h in run["historical_controllers"]),
        "",
    ])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("fragment")
    args = ap.parse_args()
    assert args.tag.replace("_", "").isalnum(), "tag: letters, digits, underscores only"
    frag = json.loads(Path(args.fragment).read_text())
    allowed = {"expected_generation", "ZCODE_CURRENT_RUN", "ACTIVE_WORKFLOW", "CURRENT_STATE"}
    assert set(frag) <= allowed, f"unknown fragment keys: {set(frag) - allowed}"
    run_path = AUDIT / RUN
    old_run = json.loads(run_path.read_text()) if run_path.exists() else {"generation": 0}
    if run_path.exists():
        assert "expected_generation" in frag, "expected_generation is required once the run record exists"
    exp = frag.get("expected_generation", 0)
    if old_run["generation"] != exp:
        sys.exit(f"REFUSED: live record is generation {old_run['generation']}, fragment was built from {exp}")
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    new_run = copy.deepcopy(frag["ZCODE_CURRENT_RUN"])
    new_run.update(generation=exp + 1, published_at_utc=now, published_by_tag=args.tag,
                   generation_history=old_run.get("generation_history", []) + [{"generation": exp + 1, "at_utc": now, "tag": args.tag}])
    plan, cs_new = [], None
    for fname in LEDGERS:
        name = fname[:-5]
        if name not in frag:
            continue
        live = AUDIT / fname
        snap = AUDIT / f"{fname[:-5]}_BEFORE_ZCODE_{args.tag}_2026_12_04.json"
        assert not snap.exists(), f"refusing: snapshot {snap.name} exists"
        data = json.loads(live.read_text())
        updated = dict(data)
        for key, value in frag[name].items():
            updated[key] = deep_merge(data.get(key, {}), value) if key == LIVE_KEY else copy.deepcopy(value)
        updated["updated_at_utc"] = now
        updated["current_run_authority"] = REL + RUN
        plan.append((fname, live, snap, updated))
        if name == "CURRENT_STATE":
            cs_new = updated
    run_snap = AUDIT / f"{RUN[:-5]}_BEFORE_ZCODE_{args.tag}_2026_12_04.json"
    assert not run_snap.exists(), f"refusing: snapshot {run_snap.name} exists"
    plan.append((RUN, run_path, run_snap, new_run))
    cs_new = cs_new or json.loads((AUDIT / "CURRENT_STATE.json").read_text())
    live_import = cs_new["native_mechanism_phase"]["current_common_import"].split(".")[0]
    if live_import != new_run["frontier"]["common_import"]:
        sys.exit(f"REFUSED: frontier {new_run['frontier']['common_import']} but CURRENT_STATE would say {live_import}")
    for _, live, snap, _ in plan:
        if live.exists():
            shutil.copy2(live, snap)
    for _, live, _, obj in plan:
        tmp = live.with_name(live.name + f".tmp_{args.tag}")
        tmp.write_text(json.dumps(obj, indent=2) + "\n")
        os.replace(tmp, live)
    (AUDIT / SHEET).write_text(render_sheet(new_run))
    print(f"published generation {exp + 1} (tag {args.tag}); files: {[n for n, *_ in plan]}; sheet: {SHEET}")


if __name__ == "__main__":
    main()
