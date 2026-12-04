"""[PROVISIONAL: covering] Exact fixed-input residual-cell partition.

This is a report-only covering diagnostic. Each parent's saved closed leaf
boxes induce a finite denominator-16 coordinate grid. The script retains only
uncovered open cells that contain a strictly sorted admissible point. Main
boxes with boundary-only contact cannot cover an open cell and are counted in
the companion intersection report. A 90-second wall-time cap checkpoints only
fully completed parent ordinals.
"""
from pathlib import Path
from itertools import product
import gzip, hashlib, json, time

ROOT = Path('/Users/trentpalelei/Desktop/Math Ex')
OUT = ROOT / 'reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02'
ROOTS = ROOT / 'experiments/n8/bandwin_2529_resisters_v1.json'
LEAVES = ROOT / 'experiments/n8/bandwin_2529_split_leaves_v1.json'
MAIN = ROOT / 'experiments/n8/bandwin_2529_pieces_v2.jsonl'
SPLITTER = ROOT / 'experiments/n8/bandwin_2529_split_v1.py'
INTERSECTIONS = OUT / 'band2529_population_positive_intersections_v1.jsonl.gz'
INDEX_SUMMARY = OUT / 'band2529_population_intersection_index_v1.json'
INDEX_SCRIPT = OUT / 'band2529_population_intersection_index_v1.py'
RESIDUALS = OUT / 'band2529_population_sorted_residual_cells_v4.jsonl.gz'
PARENT_ROWS = OUT / 'band2529_population_parent_status_v4.jsonl.gz'
SUMMARY = OUT / 'band2529_population_domain_subtraction_v4.json'
SCRIPT = Path(__file__)
LIMIT_SECONDS = 90
MAX_GRID_CELLS = 3_000_000
MAX_RESIDUAL_BYTES = 300_000_000
for output_path in (RESIDUALS, PARENT_ROWS, SUMMARY):
    assert not output_path.exists(), f'Refusing to overwrite versioned output: {output_path}'

INPUTS = [SPLITTER, ROOTS, LEAVES, MAIN, INDEX_SCRIPT, INTERSECTIONS, INDEX_SUMMARY, SCRIPT]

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
assert all(len(r) == 6 and all(type(x) is int for x in r) and
           all(a <= b for a, b in zip(r, r[1:])) for r in roots)
for rows in (leaves, main):
    assert all(type(p['D']) is int and p['D'] > 0 and 16 % p['D'] == 0 for p in rows)
    assert all(type(v) is int for p in rows for v in p['K'] + p['W'])
    assert all(w >= 0 for p in rows for w in p['W'])
    assert all(p['K'][0] == p['D'] and p['W'][0] == 0 for p in rows)
assert all(p['D'] == 1 for p in main)
assert index_summary['family_intersection_counts'].get('main_piece_positive', 0) == 0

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
parent_status_counts = {'closed_union_covers_sorted_parent': 0,
                        'omitted_admissible_open_region': 0}
completed = 0
residual_count = 0
residual_bytes_written = 0
total_grid_cells = 0
timed_out = False
stop_reason = None

with gzip.open(RESIDUALS, 'wt', encoding='utf-8', newline='\n', compresslevel=6) as out, \
     gzip.open(PARENT_ROWS, 'wt', encoding='utf-8', newline='\n', compresslevel=6) as parent_out:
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
            line = json.dumps(
                [parent_id] +
                [clo[i] - root[i] * 16 for i in range(6)] +
                [chi[i] - root[i] * 16 for i in range(6)],
                separators=(',', ':')) + '\n'
            out.write(line)
            residual_bytes_written += len(line.encode('utf-8'))
        parent_row = {
            'parent_id': parent_id,
            'tuple': root,
            'positive_leaf_intersection_count': len(pieces),
            'open_grid_cell_count': grid_n,
            'uncovered_open_cell_count': uncovered,
            'uncovered_unsorted_only_cell_count': unsorted_only,
            'uncovered_strictly_sorted_cell_count': sorted_residual,
            'geometric_status': 'omitted_admissible_open_region' if sorted_residual else 'closed_union_covers_sorted_parent',
            'paid_parent_cascade': parent_id == 0 and root == [2, 2, 3, 5, 7, 25]
        }
        parent_status_counts[parent_row['geometric_status']] += 1
        parent_out.write(json.dumps(parent_row, separators=(',', ':')) + '\n')
        completed = parent_id + 1
        if completed % 1000 == 0:
            print(f'completed parents={completed} residual_cells={residual_count} elapsed={time.monotonic()-start:.1f}s', flush=True)
        if total_grid_cells >= MAX_GRID_CELLS:
            stop_reason = 'grid_cell_cap'
        elif residual_bytes_written >= MAX_RESIDUAL_BYTES:
            stop_reason = 'residual_uncompressed_byte_cap'
        elif time.monotonic() - start >= LIMIT_SECONDS:
            stop_reason = 'wall_time_cap'
        if stop_reason is not None:
            timed_out = completed < len(roots)
            break

after = {str(p.relative_to(ROOT)): sha(p) for p in INPUTS}
assert before == after, 'An input changed during the stable-read interval.'
summary = {
    'scope': '[PROVISIONAL: covering] Exact subtraction of the fixed saved resister closed boxes from original integer unit parents, keeping only uncovered open cells with a strictly sorted admissible interior. No new arrangements, cascade runs, certifier calls, or generated pieces.',
    'status': 'partial_parent_prefix' if timed_out else 'all_parents_complete',
    'stop_reason': stop_reason or 'completed_all_parents',
    'completed_parent_count': completed,
    'total_parent_count': len(roots),
    'first_unprocessed_parent_id': completed if timed_out else None,
    'runtime_limit_seconds': LIMIT_SECONDS,
    'grid_cell_cap': MAX_GRID_CELLS,
    'residual_uncompressed_byte_cap': MAX_RESIDUAL_BYTES,
    'residual_record_schema': '[parent_id, lo1_tick16, lo2_tick16, lo3_tick16, lo4_tick16, lo5_tick16, lo6_tick16, hi1_tick16, hi2_tick16, hi3_tick16, hi4_tick16, hi5_tick16, hi6_tick16]; offsets are relative to that parent tuple, coordinates lie in open intervals, and strict sorting 1<x1<...<x6 is imposed. Every record is a symbolic orthotope, never a sampled vector.',
    'input_sha256_before': before,
    'input_sha256_after': after,
    'positive_relation_index_sha256': sha(INTERSECTIONS),
    'parent_status_counts': parent_status_counts,
    'total_open_grid_cells_processed': total_grid_cells,
    'uncovered_sorted_open_cells_retained': residual_count,
    'retained_residual_uncompressed_bytes': residual_bytes_written,
    'retained_region_file': str(RESIDUALS.relative_to(ROOT)),
    'retained_region_sha256': sha(RESIDUALS),
    'per_parent_status_file': str(PARENT_ROWS.relative_to(ROOT)),
    'per_parent_status_sha256': sha(PARENT_ROWS),
    'coverage_argument': {
        'cell_partition': 'Every source box face is a grid cut, so each open grid cell is either wholly inside a closed source box or has interior disjoint from every source box.',
        'strict_sorted_feasibility': 'Necessary and sufficient: with absolute scaled lower endpoints a_i and upper endpoints b_i, including pinned coordinate 16, each prefix maximum max(16,a_1,...,a_i) is strictly less than b_i. Sufficiency uses x_i=prefixmax_i+i*epsilon for sufficiently small positive epsilon.',
        'internal_grid_faces': 'The finite union of internal denominator-16 grid hyperplanes has empty interior. For a strict sorted point x, interpolate toward y_i=k_i+i/7, which is strict and off every denominator-16 face. Each coordinate hits each cut at at most one interpolation parameter; choose parameters tending to zero outside that finite exceptional set. Thus strict sorted points off all cuts are dense in the strict sorted parent.',
        'weak_sorted_faces': 'For any weakly sorted point x in the parent, interpolate toward y_i=k_i+i/7. The interpolation is strictly ordered for every positive parameter and tends to x. Since the finite union of emitted closed boxes is closed, coverage of all covered open-cell strict interiors extends first across internal grid faces to all strict sorted points, then to ties and outer parent faces.',
        'main_family': 'Exact intersection index found zero main-piece positive-volume intersections with these parents; boundary-only contacts cannot cover an open grid cell.'
    },
    'paid_cascade_annotation': 'Parent id 0, tuple (2,2,3,5,7,25), has the independently proved Parent2529CascadeCompositionV1 cascade result even if its stored-piece union is incomplete. Geometric omission is not itself an isolation failure.'
}
SUMMARY.write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({k: summary[k] for k in ('status','stop_reason','completed_parent_count','total_parent_count','parent_status_counts','total_open_grid_cells_processed','uncovered_sorted_open_cells_retained','retained_residual_uncompressed_bytes','retained_region_file')}, indent=2))
