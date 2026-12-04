"""Exact fixed-input residual-cell partition; no generation or cascade runs.

This is a report-only covering diagnostic. Each parent's saved closed leaf
boxes induce a finite denominator-16 coordinate grid. The script retains only
uncovered open cells that contain a strictly sorted admissible point. Main
boxes with boundary-only contact cannot cover an open cell and are counted in
the companion intersection report. A 90-second wall-time cap checkpoints only
fully completed parent ordinals.
"""
from pathlib import Path
from itertools import product
from fractions import Fraction
import gzip, hashlib, json, time

ROOT = Path('/Users/trentpalelei/Desktop/Math Ex')
OUT = ROOT / 'reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02'
ROOTS = ROOT / 'experiments/n8/bandwin_2529_resisters_v1.json'
LEAVES = ROOT / 'experiments/n8/bandwin_2529_split_leaves_v1.json'
MAIN = ROOT / 'experiments/n8/bandwin_2529_pieces_v2.jsonl'
SPLITTER = ROOT / 'experiments/n8/bandwin_2529_split_v1.py'
INTERSECTIONS = OUT / 'band2529_population_positive_intersections_v1.jsonl.gz'
INDEX_SUMMARY = OUT / 'band2529_population_intersection_index_v1.json'
RESIDUALS = OUT / 'band2529_population_sorted_residual_cells_v1.jsonl.gz'
SUMMARY = OUT / 'band2529_population_domain_subtraction_v1.json'
LIMIT_SECONDS = 90

INPUTS = [SPLITTER, ROOTS, LEAVES, MAIN, INTERSECTIONS, INDEX_SUMMARY]

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()

before = {str(p.relative_to(ROOT)): sha(p) for p in INPUTS}
roots = json.loads(ROOTS.read_text())
leaves = json.loads(LEAVES.read_text())
main = [json.loads(line) for line in MAIN.read_text().splitlines() if line.strip()]
index_summary = json.loads(INDEX_SUMMARY.read_text())
assert index_summary['parent_count'] == len(roots)
assert all(len(r) == 6 and all(a <= b for a, b in zip(r, r[1:])) for r in roots)
for rows in (leaves, main):
    assert all(p['D'] > 0 and 16 % p['D'] == 0 for p in rows)
    assert all(w >= 0 for p in rows for w in p['W'])
    assert all(p['K'][0] == p['D'] and p['W'][0] == 0 for p in rows)

boxes = [[] for _ in roots]
with gzip.open(INTERSECTIONS, 'rt', encoding='utf-8') as f:
    for line in f:
        row = json.loads(line)
        assert row['family'] == 'resister_leaf'
        pid = row['parent_id']
        # Exact clipped face coordinates become integer ticks in units 1/16.
        lo = tuple(n * (16 // d) for n, d in row['closed_clip_lo_num_den'])
        hi = tuple(n * (16 // d) for n, d in row['closed_clip_hi_num_den'])
        assert all(roots[pid][i] * 16 <= lo[i] < hi[i] <= (roots[pid][i] + 1) * 16 for i in range(6))
        boxes[pid].append((lo, hi, row['source_id']))
assert max(map(len, boxes), default=0) <= 16
assert all(len(boxes[i]) == index_summary['per_parent'][i]['resister_leaf_positive'] for i in range(len(roots)))

start = time.monotonic()
parent_rows = []
completed = 0
residual_count = 0
total_grid_cells = 0
timed_out = False

with gzip.open(RESIDUALS, 'wt', encoding='utf-8', newline='\n', compresslevel=6) as out:
    for parent_id, (root, pieces) in enumerate(zip(roots, boxes)):
        cuts = [{root[i] * 16, (root[i] + 1) * 16} for i in range(6)]
        for lo, hi, _source_id in pieces:
            for i in range(6):
                cuts[i].add(lo[i]); cuts[i].add(hi[i])
        ordered = [sorted(c) for c in cuts]
        intervals = [[(v[j], v[j + 1]) for j in range(len(v) - 1)] for v in ordered]
        grid_n = 1
        for axis in intervals:
            grid_n *= len(axis)
        total_grid_cells += grid_n
        uncovered = unsorted_only = sorted_residual = 0
        for cell in product(*intervals):
            clo = tuple(x[0] for x in cell)
            chi = tuple(x[1] for x in cell)
            covered = any(all(blo[i] <= clo[i] and chi[i] <= bhi[i] for i in range(6))
                          for blo, bhi, _ in pieces)
            if covered:
                continue
            uncovered += 1
            # Strict feasibility of 1 < x_1 < ... < x_6 in the open cell.
            # All endpoints are scaled by 16; include pinned coordinate 1.
            prefix_max = 16
            feasible = True
            for i in range(6):
                prefix_max = max(prefix_max, clo[i])
                if prefix_max >= chi[i]:
                    feasible = False
                    break
            if not feasible:
                unsorted_only += 1
                continue
            sorted_residual += 1
            residual_count += 1
            out.write(json.dumps({
                'parent_id': parent_id,
                'offset_lo_ticks_16': [clo[i] - root[i] * 16 for i in range(6)],
                'offset_hi_ticks_16': [chi[i] - root[i] * 16 for i in range(6)],
                'coordinate_domain': 'product of open intervals; impose 1<x1<...<x6'
            }, separators=(',', ':')) + '\n')
        parent_rows.append({
            'parent_id': parent_id,
            'tuple': root,
            'positive_leaf_intersection_count': len(pieces),
            'open_grid_cell_count': grid_n,
            'uncovered_open_cell_count': uncovered,
            'uncovered_unsorted_only_cell_count': unsorted_only,
            'uncovered_strictly_sorted_cell_count': sorted_residual,
            'geometric_status': 'omitted_admissible_open_region' if sorted_residual else 'closed_union_covers_sorted_parent',
            'paid_parent_cascade': parent_id == 0 and root == [2, 2, 3, 5, 7, 25]
        })
        completed = parent_id + 1
        if completed % 1000 == 0:
            print(f'completed parents={completed} residual_cells={residual_count} elapsed={time.monotonic()-start:.1f}s', flush=True)
        if time.monotonic() - start >= LIMIT_SECONDS:
            timed_out = completed < len(roots)
            break

after = {str(p.relative_to(ROOT)): sha(p) for p in INPUTS}
assert before == after, 'An input changed during the stable-read interval.'
summary = {
    'scope': 'Exact subtraction of the fixed saved resister closed boxes from original integer unit parents, keeping only uncovered open cells with a strictly sorted admissible interior. No new arrangements, cascade runs, certifier calls, or generated pieces.',
    'status': 'partial_parent_prefix' if timed_out else 'all_parents_complete',
    'completed_parent_count': completed,
    'total_parent_count': len(roots),
    'first_unprocessed_parent_id': completed if timed_out else None,
    'runtime_limit_seconds': LIMIT_SECONDS,
    'input_sha256_before': before,
    'input_sha256_after': after,
    'positive_relation_index_sha256': sha(INTERSECTIONS),
    'per_parent_results': parent_rows,
    'total_open_grid_cells_processed': total_grid_cells,
    'uncovered_sorted_open_cells_retained': residual_count,
    'retained_region_file': str(RESIDUALS.relative_to(ROOT)),
    'retained_region_sha256': sha(RESIDUALS),
    'coverage_argument': {
        'cell_partition': 'Every source box face is a grid cut, so each open grid cell is either wholly inside a closed source box or has interior disjoint from every source box.',
        'strict_sorted_feasibility': 'Necessary and sufficient: with absolute scaled lower endpoints a_i and upper endpoints b_i, including pinned coordinate 16, each prefix maximum max(16,a_1,...,a_i) is strictly less than b_i. Sufficiency uses x_i=prefixmax_i+i*epsilon for sufficiently small positive epsilon.',
        'weak_sorted_faces': 'A strict point y_i=k_i+i/7 lies in every sorted unit parent; interpolation from any weakly sorted point to y proves density of strict order. A finite union of closed boxes is closed, so coverage of all strict sorted points extends to ties and parent faces.',
        'main_family': 'Exact intersection index found zero main-piece positive-volume intersections with these parents; boundary-only contacts cannot cover an open grid cell.'
    },
    'paid_cascade_annotation': 'Parent id 0, tuple (2,2,3,5,7,25), has the independently proved Parent2529CascadeCompositionV1 cascade result even if its stored-piece union is incomplete. Geometric omission is not itself an isolation failure.'
}
SUMMARY.write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({k: summary[k] for k in ('status','completed_parent_count','total_parent_count','total_open_grid_cells_processed','uncovered_sorted_open_cells_retained','retained_region_file')}, indent=2))
