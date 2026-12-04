"""ZCode ledger updater (2026-12-04 resumption).

Usage, from the workspace root:
  python3 reports/n8_exhaustive_audit_2026_12_01/zcode_ledger_update_2026_12_04_v1.py --tag TAG fragment.json

fragment.json = {"ACTIVE_WORKFLOW": {...}, "CURRENT_STATE": {...}}.
For each ledger named in the fragment:
  1. refuse if the snapshot  <LEDGER>_BEFORE_ZCODE_<TAG>_2026_12_04.json  already exists;
  2. copy the current ledger byte-for-byte to that snapshot (ledgers are live files; every
     change keeps the bytes it replaced);
  3. merge: a top-level key `zcode_root_2026_12_04` is deep-merged into the existing object of
     that name (dicts merge recursively, other values are replaced); any other top-level key in
     the fragment replaces the ledger's value; nothing else in the ledger is touched;
  4. set `updated_at_utc` and write back with indent 2 and a trailing newline.
Both ledgers are updated or neither is.
"""
from pathlib import Path
import argparse, copy, datetime, json, shutil, sys

AUDIT = Path("/Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01")
LEDGERS = ("ACTIVE_WORKFLOW.json", "CURRENT_STATE.json")
LIVE_KEY = "zcode_root_2026_12_04"


def deep_merge(base, extra):
    out = copy.deepcopy(base)
    for k, v in extra.items():
        if isinstance(v, dict) and isinstance(out.get(k), dict):
            out[k] = deep_merge(out[k], v)
        else:
            out[k] = copy.deepcopy(v)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("fragment")
    args = ap.parse_args()
    assert args.tag.replace("_", "").isalnum(), "tag: letters, digits, underscores only"
    frag = json.loads(Path(args.fragment).read_text())
    names = {n[:-5] for n in LEDGERS}  # fragment keys name the ledger without ".json"
    assert set(frag) <= names, f"unknown ledger in fragment: {set(frag) - names}"
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    plan = []
    for name, section in frag.items():
        live = AUDIT / f"{name}.json"
        snap = AUDIT / f"{name}_BEFORE_ZCODE_{args.tag}_2026_12_04.json"
        assert not snap.exists(), f"refusing: snapshot {snap.name} exists"
        data = json.loads(live.read_text())
        updated = dict(data)
        for key, value in section.items():
            updated[key] = deep_merge(data.get(key, {}), value) if key == LIVE_KEY else copy.deepcopy(value)
        updated["updated_at_utc"] = now
        plan.append((name, live, snap, updated))
    for name, live, snap, updated in plan:
        shutil.copy2(live, snap)
        live.write_text(json.dumps(updated, indent=2) + "\n")
        print(f"{name}: snapshot {snap.name}; top-level keys written: {sorted(frag[name])}")


if __name__ == "__main__":
    main()
