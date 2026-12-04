"""ZCode ledger updater v3 (2026-12-04): v2 plus explicit declaration of new and dropped top-level keys.

Why v3: the first v2 publication created a misspelled top-level key (`windown_2026_12_04`) because a section key
that did not exist in the ledger was accepted as a new key. v3 refuses that unless the key is declared.

Usage, from the workspace root:
  python3 reports/n8_exhaustive_audit_2026_12_01/zcode_ledger_update_2026_12_04_v3.py --tag TAG fragment.json

fragment.json keys (all optional except as stated):
  "expected_generation": int    generation of ZCODE_CURRENT_RUN.json the fragment was built from
                                 (required once that file exists)
  "ZCODE_CURRENT_RUN": {...}    the new authoritative record; generation, timestamps and history are set here
  "ACTIVE_WORKFLOW": {...}      top-level keys of ACTIVE_WORKFLOW.json
  "CURRENT_STATE": {...}        the same for CURRENT_STATE.json
Inside a ledger section:
  `zcode_root_2026_12_04` is deep-merged;
  "__new__": [keys]             top-level keys that do not exist yet and are being created;
  "__drop__": [keys]            existing top-level keys being removed (each must exist);
  every other key replaces the ledger's value and must already exist there unless listed in "__new__".

Steps: refuse on an existing snapshot; refuse on a generation mismatch; refuse if the frontier in the new record
and `native_mechanism_phase.current_common_import` of the resulting CURRENT_STATE disagree; snapshot each file that
will change, byte for byte; write temporary files and rename them into place; render ZCODE_CURRENT_RUN_SHEET.md.
Run zcode_consistency_check_2026_12_04_v2.py afterwards. It is read-only.
"""
from pathlib import Path
import argparse, copy, datetime, json, os, shutil, sys

AUDIT = Path("/Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01")
REL = "reports/n8_exhaustive_audit_2026_12_01/"
LEDGERS = ("ACTIVE_WORKFLOW.json", "CURRENT_STATE.json")
RUN, SHEET = "ZCODE_CURRENT_RUN.json", "ZCODE_CURRENT_RUN_SHEET.md"
LIVE_KEY, NEW, DROP = "zcode_root_2026_12_04", "__new__", "__drop__"


def deep_merge(base, extra):
    out = copy.deepcopy(base)
    for k, v in extra.items():
        out[k] = deep_merge(out[k], v) if isinstance(v, dict) and isinstance(out.get(k), dict) else copy.deepcopy(v)
    return out


def render_sheet(run):
    fr, act = run["frontier"], run["active_item"]
    list_ = lambda xs: ", ".join(xs) if xs else "none"
    return "\n".join([
        "# Current run sheet, n=8 report workflow",
        f"Generated from `{RUN}`, generation {run['generation']}, published {run['published_at_utc']} by tag `{run['published_by_tag']}`. Do not edit; regenerate from the record.", "",
        f"- Scope: {run['scope']}",
        f"- Controller: `{run['controller_id']}`, epoch `{run['controller_epoch']}` ({run['execution_provider']}).",
        "- Owner authority: " + " | ".join(run["owner_authorization_ref"]),
        f"- Mode: {run['mode']}",
        f"- Wakeups: {run['wakeup_mechanism']}",
        f"- Last runtime observation: {run['last_runtime_observation']}",
        f"- Frontier: `{fr['common_import']}`, record `{fr['verification_record']}`. Goal complete: {fr['goal_complete']}. {fr['G1_G2']}.",
        f"- Active item: {act['item']} State: {act['state']}",
        f"- Next: {act['next']}",
        f"- Running: {list_(run['running_run_ids'])}",
        f"- Ready packets: {list_(run['ready_packet_ids'])}",
        f"- Paused (no refill without owner direction): {list_(run['paused'])}",
        "- Owed gates: " + " | ".join(run["review_gate_ids"]),
        "- Owner decisions pending: " + " | ".join(run["owner_decisions_pending"]),
        "- Historical controllers: " + " | ".join(f"{h['controller']}: {h['state']}" for h in run["historical_controllers"]),
        "",
    ])


def apply_section(name, section, data):
    declared_new, dropped = set(section.get(NEW, [])), list(section.get(DROP, []))
    updated = dict(data)
    for key, value in section.items():
        if key in (NEW, DROP):
            continue
        if key == LIVE_KEY:
            updated[key] = deep_merge(data.get(key, {}), value)
            continue
        if key not in data and key not in declared_new:
            sys.exit(f"REFUSED: {name} has no top-level key `{key}` and it is not declared in __new__")
        updated[key] = copy.deepcopy(value)
    for key in dropped:
        if key not in updated:
            sys.exit(f"REFUSED: {name} cannot drop `{key}`: not present")
        del updated[key]
    return updated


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
        snap = AUDIT / f"{name}_BEFORE_ZCODE_{args.tag}_2026_12_04.json"
        assert not snap.exists(), f"refusing: snapshot {snap.name} exists"
        data = json.loads(live.read_text())
        updated = apply_section(name, frag[name], data)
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
