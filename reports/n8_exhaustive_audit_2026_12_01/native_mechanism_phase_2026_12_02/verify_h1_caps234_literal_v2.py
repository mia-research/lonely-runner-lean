"""Read-only source-to-literal provenance check for H1Caps234JoinV2.lean.

This verifies the literal row table against the existing batch-6 reconciliation
ledger. It does not generate arrangements, alter the Lean source, or run Lean.
"""
from __future__ import annotations

import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "batch6_caps_reconciliation_v1.json"
LEAN = HERE / "H1Caps234JoinV2.lean"
OUTPUT = HERE / "h1_caps234_literal_provenance_v2.json"
EXPECTED_SOURCE_SHA256 = "8a7c037b7fa104925d6cee1f0c10ae3b7d81f7ca874104e4924749ca5fa1d7ad"
HULL_SCALED_BOUNDS = [(198, 201), (237, 240), (268, 272), (334, 336), (448, 450), (2339, 2350)]

source_bytes = SOURCE.read_bytes()
source_sha = hashlib.sha256(source_bytes).hexdigest()
assert source_sha == EXPECTED_SOURCE_SHA256, (source_sha, EXPECTED_SOURCE_SHA256)
source = json.loads(source_bytes)
rows = source["ledger"]
assert len(rows) == 234
assert len({row["stored_leaf_id"] for row in rows}) == 234
assert all(row["D"] == 64 for row in rows)
assert all(len(row["n"]) == 6 and all(type(n) is int for n in row["n"]) for row in rows)

lean_text = LEAN.read_text()
start = lean_text.index("def caps234Rows : List StoredCapsRoot := [")
end = lean_text.index("\n]\n\ndef RowBoxBounds", start)
block = lean_text[start:end]
entry_pattern = re.compile(r"⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*⟩")
literal = [tuple(map(int, match)) for match in entry_pattern.findall(block)]
assert len(literal) == 234, len(literal)
source_rows = [(row["stored_leaf_id"], row["D"], *row["n"]) for row in rows]
assert literal == source_rows, "Lean literal rows differ from source ledger or source ordering"

for row in rows:
    n = row["n"]
    assert all(Fraction(row["lo"][i + 1]) == Fraction(n[i], 64) for i in range(6))
    assert all(Fraction(row["hi"][i + 1]) == Fraction(n[i] + 1, 64) for i in range(6))
    assert all(lower <= n[i] and n[i] + 1 <= upper for i, (lower, upper) in enumerate(HULL_SCALED_BOUNDS))

canonical_rows = [
    {"stored_leaf_id": leaf_id, "D": denominator, "n": list(n)}
    for leaf_id, denominator, *n in literal
]
canonical = json.dumps(canonical_rows, sort_keys=True, separators=(",", ":")).encode()
provenance = {
    "scope": "literal transcription and hull-bound verification for exactly the 234 existing batch-6 caps rows",
    "source": {
        "path": str(SOURCE.relative_to(HERE.parent)),
        "sha256": source_sha,
        "ledger_row_count": len(rows),
        "stored_leaf_ids_unique": True,
        "D_values": [64],
        "n_coordinate_count": 6,
        "lo_hi_exactly_match_n_over_D": True,
    },
    "literal": {
        "path": LEAN.name,
        "sha256": hashlib.sha256(LEAN.read_bytes()).hexdigest(),
        "row_count": len(literal),
        "ordered_identity_match": True,
        "canonical_rows_sha256": hashlib.sha256(canonical).hexdigest(),
        "rows": canonical_rows,
    },
    "hull_check": {
        "denominator": 64,
        "scaled_closed_hull_bounds": [list(pair) for pair in HULL_SCALED_BOUNDS],
        "all_234_root_boxes_contained": True,
        "method": "exact integer inequalities lower<=n and n+1<=upper; no floats or arrangement generation",
    },
    "lean_status": "not invoked by this script; companion V2 Lean draft awaits parent isolated compilation",
}
OUTPUT.write_text(json.dumps(provenance, indent=2) + "\n")
print(f"verified {len(literal)}/{len(rows)} literal row identities; exact source lo/hi and hull bounds; {OUTPUT}")
