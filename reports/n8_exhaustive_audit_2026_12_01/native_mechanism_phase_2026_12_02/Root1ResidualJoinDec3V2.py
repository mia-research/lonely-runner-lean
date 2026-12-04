"""[PROVISIONAL: covering] Exact six-cell Root1 domain/mechanism join.
Reads only parent id 1 in the fixed resister/root and saved residual-cell files.
No vectors, arrangements, cascade execution, or new population are generated.
"""
from fractions import Fraction as Q
from pathlib import Path
import gzip, hashlib, json

ROOT = Path('/Users/trentpalelei/Desktop/Math Ex')
P = ROOT / 'reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02'
ROOTS = ROOT / 'experiments/n8/bandwin_2529_resisters_v1.json'
CELLS = P / 'band2529_population_sorted_residual_cells_v4.jsonl.gz'
SUBTRACTION = P / 'band2529_population_domain_subtraction_v4.json'
GUARDED = P / 'Root1EndpointSlowTransferV4.lean'
HANDOVER = P / 'ClaudeRoot1Dec3HandoverV1.lean'
RESIDUAL_STEP = P / 'ClaudeRoot1Dec3ResidualStepV1.lean'
BOX_CHECK = P / 'ClaudeRoot1Dec3BoxCheckRootRecordV1.json'
OUT = P / 'Root1ResidualJoinDec3V2.json'
assert not OUT.exists(), f'refusing to overwrite {OUT}'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def qjson(x):
    return [x.numerator, x.denominator]

def interval_from_ticks(k, lo, hi):
    return (Q(k) + Q(lo, 16), Q(k) + Q(hi, 16))

def contains(outer, inner):
    return all(a <= c and d <= b for (a,b),(c,d) in zip(outer, inner))

def disjoint(a,b):
    return any(x[1] <= y[0] or y[1] <= x[0] for x,y in zip(a,b))

def all_lt_scaled(left, cl, right, cr):
    """For positive c's and open intervals, certifies cL*left < cR*right throughout."""
    return cl*left[1] <= cr*right[0]

inputs = [ROOTS, CELLS, SUBTRACTION, GUARDED, HANDOVER, RESIDUAL_STEP, BOX_CHECK]
before = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
roots = json.loads(ROOTS.read_text())
root = tuple(roots[1])
assert root == (2, 2, 4, 5, 7, 25)
rows = []
with gzip.open(CELLS, 'rt', encoding='utf-8') as f:
    for line in f:
        row = json.loads(line)
        if row[0] == 1:
            rows.append((len(rows),row))
assert len(rows) == 6
assert all(len(r) == 13 and all(type(n) is int for n in r) for _,r in rows)

# Root1Domain: g0=1; g1,g2 in [2,3], g3 in [4,5], g4 in [5,6],
# g5 in [7,8], g6 in [25,26], and g1<=g2<=g3. Saved residual points
# additionally satisfy strict ordering of all seven speeds.
root1_closed = [(Q(2),Q(3)),(Q(2),Q(3)),(Q(4),Q(5)),
                (Q(5),Q(6)),(Q(7),Q(8)),(Q(25),Q(26))]
old_slice = [(Q(41,20),Q(43,20)),(Q(23,10),Q(12,5)),
             (Q(81,20),Q(41,10)),(Q(53,10),Q(27,5)),
             (Q(149,20),Q(151,20)),(Q(507,20),Q(509,20))]
box_xy = [(Q(12,5),Q(5,2)),(Q(27,10),Q(14,5)),
          (Q(439,100),Q(441,100)),(Q(137,25),Q(138,25)),
          (Q(369,50),Q(371,50)),(Q(1279,50),Q(1281,50))]
assert all(box_xy[i][1] <= box_xy[i+1][0] for i in range(5))
assert all(old_slice[i][1] <= old_slice[i+1][0] for i in range(5))

out_rows=[]
for ordinal,r in rows:
    parent_id = r[0]
    lo,hi = r[1:7],r[7:13]
    intervals = [interval_from_ticks(root[i],lo[i],hi[i]) for i in range(6)]
    # These exact interval formulas are the literal Root1Cell0..5 Lean boxes
    # over the common open parent box; they must equal this source row.
    unit = [(Q(2),Q(3)),(Q(2),Q(3)),(Q(4),Q(5)),
            (Q(5),Q(6)),(Q(7),Q(8)),(Q(25),Q(26))]
    formulas = [
      [(Q(2),Q(9,4)),(Q(2),Q(9,4)),(Q(4),Q(5)),(Q(41,8),Q(6)),(Q(7),Q(8)),(Q(25),Q(26))],
      [(Q(2),Q(9,4)),(Q(9,4),Q(3)),(Q(4),Q(5)),(Q(5),Q(41,8)),(Q(7),Q(8)),(Q(25),Q(26))],
      [(Q(2),Q(9,4)),(Q(9,4),Q(3)),(Q(4),Q(5)),(Q(41,8),Q(6)),(Q(7),Q(8)),(Q(25),Q(26))],
      [(Q(9,4),Q(11,4)),(Q(9,4),Q(3)),(Q(4),Q(5)),(Q(41,8),Q(6)),(Q(7),Q(8)),(Q(25),Q(26))],
      [(Q(11,4),Q(3)),(Q(9,4),Q(3)),(Q(4),Q(5)),(Q(5),Q(41,8)),(Q(7),Q(8)),(Q(25),Q(26))],
      [(Q(11,4),Q(3)),(Q(9,4),Q(3)),(Q(4),Q(5)),(Q(41,8),Q(6)),(Q(7),Q(8)),(Q(25),Q(26))],
    ]
    assert intervals == formulas[ordinal], (ordinal, intervals, formulas[ordinal])
    assert all(a < b for a,b in intervals)
    assert all(root1_closed[i][0] <= intervals[i][0] and intervals[i][1] <= root1_closed[i][1]
               for i in range(6))
    # The saved-cell predicate imposes 1<g1<...<g6; coordinate intervals
    # then force every Root1Domain lower/upper bound and all required orders.
    assert intervals[0][0] > 1
    assert intervals[1][1] < intervals[2][0]
    assert intervals[2][1] <= intervals[3][0]
    assert intervals[3][1] <= intervals[4][0]
    assert intervals[4][1] <= intervals[5][0]
    contains_xy = contains(intervals,box_xy)
    disjoint_xy = disjoint(intervals,box_xy)
    contains_slice = contains(intervals,old_slice)
    disjoint_slice = disjoint(intervals,old_slice)
    assert contains_xy or disjoint_xy
    assert contains_slice or disjoint_slice
    out_rows.append({
      'parent_id':parent_id,'residual_ordinal_zero_based':ordinal,
      'source_record':r,
      'absolute_open_intervals_g1_to_g6':[[qjson(a),qjson(b)] for a,b in intervals],
      'exact_region':'these six open coordinate intervals AND 1<g1<g2<g3<g4<g5<g6',
      'whole_saved_cell_region_subset_of_Root1Domain':True,
      'BoxXY_open_subbox_contained':contains_xy,
      'BoxXY_open_subbox_disjoint':disjoint_xy,
      'Root1ResidualSlice_open_box_contained':contains_slice,
      'Root1ResidualSlice_open_box_disjoint':disjoint_slice,
      'whole_cell_is_BoxXY':False,
      'whole_cell_is_Root1ResidualSlice':False
    })
assert [r['BoxXY_open_subbox_contained'] for r in out_rows] == [False,False,False,True,False,False]
assert [r['Root1ResidualSlice_open_box_contained'] for r in out_rows] == [False,False,True,False,False,False]
assert [r['BoxXY_open_subbox_disjoint'] for r in out_rows] == [True,True,True,False,True,True]
assert [r['Root1ResidualSlice_open_box_disjoint'] for r in out_rows] == [True,True,False,True,True,True]

# Exact endpoint checks supporting the already accepted open BoxXY theorem.
# ReachesX uses its top-E/F branch and x3-at-A branch throughout this box;
# x5 is blocked at X throughout, so XClear fails strictly.
box_checks = {
 'Root1Domain_coordinate_bounds': all(root1_closed[i][0] <= box_xy[i][0] and box_xy[i][1] <= root1_closed[i][1] for i in range(6)),
 'strict_speed_order': all(box_xy[i][1] <= box_xy[i+1][0] for i in range(5)),
 'g5_gt_7': box_xy[4][0] >= 7,
 'AReached_top_branch_31g5_lt_9g6': all_lt_scaled(box_xy[4],31,box_xy[5],9),
 'AReached_top_branch_9g6_lt_33g5': all_lt_scaled(box_xy[5],9,box_xy[4],33),
 'AReached_top_branch_7g6_lt_33g4': all_lt_scaled(box_xy[5],7,box_xy[3],33),
 'ReachesX_x3_branch_7g4_lt_9g3': all_lt_scaled(box_xy[3],7,box_xy[2],9),
 'ReachesX_x3_branch_g3_lt_g4': box_xy[2][1] <= box_xy[3][0],
 'X_not_clear_x5_15g3_lt_9g5': all_lt_scaled(box_xy[2],15,box_xy[4],9),
 'X_not_clear_x5_9g5_lt_17g3': all_lt_scaled(box_xy[4],9,box_xy[2],17),
}
assert all(box_checks.values()),box_checks

# Exact endpoint checks for the already paid Root1ResidualSlice guards.
old_guard_checks = {
 'within_Root1Domain_box': all(root1_closed[i][0] <= old_slice[i][0] and old_slice[i][1] <= root1_closed[i][1] for i in range(6)),
 'strict_order': all(old_slice[i][1] <= old_slice[i+1][0] for i in range(5)),
 'guard_9g3_le_7g4': all_lt_scaled(old_slice[2],9,old_slice[3],7),
 'guard_41g3_le_7g6': all_lt_scaled(old_slice[2],41,old_slice[5],7),
}
assert all(old_guard_checks.values()),old_guard_checks

sub=json.loads(SUBTRACTION.read_text())
summary={
 'rules':[1,7,8,9,13,15,16,18,20,22],
 'grade':'[L, partial-domain application; provisional exact box containment]',
 'scope':'Only six existing saved residual records for parent id 1; no new arrangement, vector, population, cascade, or certifier run.',
 'supersedes':'Root1ResidualJoinDec3V1: its Lean Cell1 predicate incorrectly added g3<33/8; authoritative source row has hi3=16 and exact interval (4,5). V1 remains preserved.',
 'provisional_tag':'[PROVISIONAL: covering] applies to all geometric containment and logical-union/complement statements below.',
 'parent_id':1,'parent_tuple':list(root),
 'root1_domain_literal':'g0=1; 2≤g1,g2≤3; 4≤g3≤5; 5≤g4≤6; 7≤g5≤8; 25≤g6≤26; g1≤g2≤g3.',
 'root1_cell_join':"Every saved open cell (each row's open coordinate intervals plus strict order 1<g1<...<g6) is contained in Root1Domain. This is a whole-cell family-domain join, not a whole-cell cascade result.",
 'cells':out_rows,
 'old_guard_predicate':'9*g3≤7*g4 ∧ 41*g3≤7*g6 (closed faces included). The accepted Root1EndpointSlowTransferV4 consumer discharges this subdomain by CascadeFixes.',
 'old_guard_open_box':'Root1ResidualSlice (strict open intervals from Root1EndpointSlowTransferV4) lies inside exact saved cell ordinal 2; its box has both old guards by exact endpoint checks. It is a partial cell match, not a whole-cell match.',
 'old_guard_open_box_checks':{k:bool(v) for k,v in old_guard_checks.items()},
 'new_main_predicate':'ReachesX(g) → XClear(g), with XClear being the conjunction of negations of its three strict open X-blocker windows. Accepted ClaudeRoot1Dec3HandoverV1.root1_cascade_fixes discharges this subdomain in Root1Domain.',
 'BoxXY_predicate':'Exact open BoxXY in ClaudeRoot1Dec3ResidualStepV1; accepted boxXY_cascade_fixes proves CascadeFixes on it. Exact BoxXY lies inside saved residual cell ordinal 3 and is disjoint from 0,1,2,4,5.',
 'BoxXY_exact_checks':box_checks,
 'paid_union_by_cell':'[PROVISIONAL: covering] In each saved cell C_i, paid subdomain is C_i ∩ (OldGuard ∪ (ReachesX→XClear) ∪ BoxXY). BoxXY contributes only for i=3. The exact complementary logical condition is C_i ∩ ¬OldGuard ∩ ReachesX ∩ ¬XClear ∩ ¬BoxXY. This complement is not a proof gap count or an isolation failure.',
 'boundary_scope':'The six saved cells are open coordinate intervals with strict speed order; their outer tick faces and ties are excluded. OldGuard includes equality faces because its comparisons are non-strict. XClear includes equality at every strict blocker-window face. Root1ResidualSlice and BoxXY use strict open faces. No theorem here extends the saved-cell claims to excluded tick faces or to all weakly sorted Root1 points.',
 'unresolved':'Within each exact cell, the portion ReachesX ∧ ¬XClear outside BoxXY and outside OldGuard remains NOT UNDERSTOOD under ClaudeRoot1Dec3ReportV4. No universal Root1 or other-root conclusion follows.',
 'source_hashes':{
   'experiments/n8/bandwin_2529_resisters_v1.json':before[str(ROOTS.relative_to(ROOT))],
   'band2529_population_sorted_residual_cells_v4.jsonl.gz':before[str(CELLS.relative_to(ROOT))],
   'band2529_population_domain_subtraction_v4.json':before[str(SUBTRACTION.relative_to(ROOT))],
   'Root1EndpointSlowTransferV4.lean':before[str(GUARDED.relative_to(ROOT))],
   'ClaudeRoot1Dec3HandoverV1.lean':before[str(HANDOVER.relative_to(ROOT))],
   'ClaudeRoot1Dec3ResidualStepV1.lean':before[str(RESIDUAL_STEP.relative_to(ROOT))],
   'ClaudeRoot1Dec3BoxCheckRootRecordV1.json':before[str(BOX_CHECK.relative_to(ROOT))]
 },
 'stable_read_after':{},
 'script_sha256':None
}
after={str(p.relative_to(ROOT)):sha(p) for p in inputs}
assert before==after,'an authoritative input changed during stable read'
summary['stable_read_after']=after
summary['script_sha256']=sha(Path(__file__))
OUT.write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({'output':str(OUT.relative_to(ROOT)),'sha256':sha(OUT),'cells':len(rows),
  'boxXY_cells':[r['residual_ordinal_zero_based'] for r in out_rows if r['BoxXY_open_subbox_contained']],
  'old_slice_cells':[r['residual_ordinal_zero_based'] for r in out_rows if r['Root1ResidualSlice_open_box_contained']],
  'input_hashes':before},indent=2))
