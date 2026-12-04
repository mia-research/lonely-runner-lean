"""Stage the n=8 native-mechanism record for a commit (owner, 2026-12-04: "commit as we go").

Usage, from the workspace root:
  python3 reports/n8_exhaustive_audit_2026_12_01/zcode_commit_record_2026_12_04_v1.py

1. Refuses unless every file of the wind-down manifest still matches its recorded hash.
2. Stages exactly the files under reports/n8_exhaustive_audit_2026_12_01/ except: Lean build
   outputs (*.olean), the audit database (*.sqlite), bytecode caches, and any file larger
   than LIMIT bytes (bulk evidence data; listed so it can be backed up separately).
   Nothing outside that directory is touched.
3. Prints what was staged and what was left out. It does not commit.
"""
from pathlib import Path
import hashlib, json, subprocess

ROOT = Path("/Users/trentpalelei/Desktop/Math Ex")
REL = "reports/n8_exhaustive_audit_2026_12_01"
AUDIT = ROOT / REL
LIMIT = 2_000_000
SKIP_SUFFIX = (".olean", ".sqlite", ".pyc")

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

manifest = json.loads((AUDIT / "WINDDOWN_ARTIFACT_MANIFEST_2026_12_04_v1.json").read_text())
bad = [rel for rel, rec in manifest["files"].items() if not (ROOT / rel).exists() or sha(ROOT / rel) != rec["sha256"]]
assert not bad, f"frozen artifacts changed; refusing to stage: {bad[:5]}"

stage, left = [], []
for p in sorted(AUDIT.rglob("*")):
    if not p.is_file() or "__pycache__" in p.parts or p.name == ".gitignore":
        continue
    if p.name.endswith(SKIP_SUFFIX):
        continue
    (left if p.stat().st_size > LIMIT else stage).append(p)

add = subprocess.run(["git", "-C", str(ROOT), "add", "--pathspec-from-file=-", "--pathspec-file-nul"],
                     input=b"\0".join(str(p.relative_to(ROOT)).encode() for p in stage) + b"\0", capture_output=True)
if add.returncode != 0:  # e.g. a path ignored by a .gitignore rule: show the rule, not the list
    err = add.stderr.decode(errors="replace").strip().splitlines()
    first = err[:1] + [l for l in err if "ignored by" in l][:1]
    raise SystemExit("git add failed: " + " | ".join(first) + f" | {len(err)} lines")
n_out = subprocess.run(["git", "-C", str(ROOT), "diff", "--cached", "--name-only"], capture_output=True, text=True, check=True).stdout.splitlines()
size = sum(p.stat().st_size for p in stage)
print(f"staged {len(n_out)} files, {size / 1e6:.1f} MB, all under {REL}/: {all(x.startswith(REL + '/') for x in n_out)}")
print(f"left out: {len(left)} files over {LIMIT} bytes, {sum(p.stat().st_size for p in left) / 1e6:.1f} MB (listed in {REL}/.gitignore)")
