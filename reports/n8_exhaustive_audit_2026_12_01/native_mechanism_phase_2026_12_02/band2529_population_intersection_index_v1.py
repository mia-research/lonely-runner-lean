"""Exact source-box index for the existing Band 25–29 rows.

Read-only. Produces positive-volume parent/piece references with exact clipped
faces, plus per-parent aggregate counts of boundary-only contacts. It does not
replay the generator, subtract coverage, or evaluate the cascade.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction
import bisect, gzip, hashlib, json

ROOT = Path('/Users/trentpalelei/Desktop/Math Ex')
OUT = ROOT / 'reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02'
ROOTS = ROOT / 'experiments/n8/bandwin_2529_resisters_v1.json'
LEAVES = ROOT / 'experiments/n8/bandwin_2529_split_leaves_v1.json'
MAIN = ROOT / 'experiments/n8/bandwin_2529_pieces_v2.jsonl'
SPLITTER = ROOT / 'experiments/n8/bandwin_2529_split_v1.py'
INDEX = OUT / 'band2529_population_positive_intersections_v1.jsonl.gz'
SUMMARY = OUT / 'band2529_population_intersection_index_v1.json'

INPUTS = [SPLITTER, ROOTS, LEAVES, MAIN]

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

class Node:
    __slots__ = ('children', 'keys', 'parent_ids')
    def __init__(self):
        self.children = {}
        self.keys = []
        self.parent_ids = []

trie = Node()
for parent_id, row in enumerate(roots):
    node = trie
    for value in row:
        node = node.children.setdefault(value, Node())
    node.parent_ids.append(parent_id)

def prepare(node):
    node.keys = sorted(node.children)
    for child in node.children.values():
        prepare(child)
prepare(trie)

parent_stats = [
    {'parent_id': i, 'tuple': row, 'resister_leaf_positive': 0,
     'resister_leaf_boundary_only': 0, 'main_piece_positive': 0,
     'main_piece_boundary_only': 0}
    for i, row in enumerate(roots)
]
family_counts = Counter()
all_dims_main_integer = all(
    p['D'] == 1 and all(isinstance(v, int) for v in p['K'] + p['W'])
    for p in main
)

with gzip.open(INDEX, 'wt', encoding='utf-8', newline='\n', compresslevel=6) as out:
    def index_family(family, rows):
        for source_id, piece in enumerate(rows):
            D = piece['D']
            ranges_closed = []
            ranges_positive = []
            for i in range(1, 7):
                K, H = piece['K'][i], piece['K'][i] + piece['W'][i]
                # Unit parent [k,k+1] has closed contact iff ceil(K/D)-1 <= k <= floor(H/D).
                ranges_closed.append(((K + D - 1) // D - 1, H // D))
                # Positive overlap iff floor(K/D) <= k <= ceil(H/D)-1.
                ranges_positive.append((K // D, (H + D - 1) // D - 1))
            path = []
            def visit(node, depth):
                if depth == 6:
                    for parent_id in node.parent_ids:
                        root_tuple = roots[parent_id]
                        clipped_lo, clipped_hi = [], []
                        positive = True
                        for i, parent_k in enumerate(root_tuple, start=1):
                            K, H = piece['K'][i], piece['K'][i] + piece['W'][i]
                            lo_n = max(K, parent_k * D)
                            hi_n = min(H, (parent_k + 1) * D)
                            clipped_lo.append([lo_n, D])
                            clipped_hi.append([hi_n, D])
                            if lo_n >= hi_n:
                                positive = False
                        stat = parent_stats[parent_id]
                        field = ('resister_leaf_' if family == 'resister_leaf' else 'main_piece_')
                        if positive:
                            stat[field + 'positive'] += 1
                            family_counts[(family, 'positive')] += 1
                            row = {'family': family, 'source_id': source_id,
                                   'parent_id': parent_id, 'parent_tuple': root_tuple,
                                   'closed_clip_lo_num_den': clipped_lo,
                                   'closed_clip_hi_num_den': clipped_hi}
                            if family == 'main_piece':
                                row['artifact_id'] = piece.get('id')
                            out.write(json.dumps(row, separators=(',', ':')) + '\n')
                        else:
                            stat[field + 'boundary_only'] += 1
                            family_counts[(family, 'boundary_only')] += 1
                    return
                low, high = ranges_closed[depth]
                first = bisect.bisect_left(node.keys, low)
                last = bisect.bisect_right(node.keys, high)
                for value in node.keys[first:last]:
                    path.append(value)
                    visit(node.children[value], depth + 1)
                    path.pop()
            visit(trie, 0)

    index_family('resister_leaf', leaves)
    index_family('main_piece', main)

after = {str(p.relative_to(ROOT)): sha(p) for p in INPUTS}
assert before == after, 'An input changed during the stable-read interval.'
summary = {
    'scope': 'Exact positive-volume parent/piece intersections; boundary-only contacts counted per parent, not emitted as relation rows. No coverage subtraction, generator replay, or cascade evaluation.',
    'input_sha256_before': before,
    'input_sha256_after': after,
    'parent_count': len(roots),
    'resister_leaf_count': len(leaves),
    'main_piece_count': len(main),
    'main_piece_faces_all_integer_unit_faces': all_dims_main_integer,
    'family_intersection_counts': {
        f'{family}_{kind}': count
        for (family, kind), count in sorted(family_counts.items())
    },
    'per_parent': parent_stats,
    'positive_relation_file': str(INDEX.relative_to(ROOT)),
    'positive_relation_sha256': sha(INDEX),
    'exact_face_encoding': 'Each clipped face coordinate is an unreduced [numerator,D] pair; both lower and upper closed faces are preserved exactly.',
    'boundary_contact_policy': 'Relations with at least one zero-width clipped coordinate are counted separately and not emitted as positive-volume relations. Their source faces remain reconstructible from family/source_id in the hashed inputs.',
    'lineage_limit': 'Saved resister leaves are post-union_merge boxes and need not retain original recursive ancestry; this is a geometric intersection index, not recovered split lineage.'
}
SUMMARY.write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({k: summary[k] for k in ('parent_count','resister_leaf_count','main_piece_count','main_piece_faces_all_integer_unit_faces','family_intersection_counts','positive_relation_file','positive_relation_sha256')}, indent=2))
