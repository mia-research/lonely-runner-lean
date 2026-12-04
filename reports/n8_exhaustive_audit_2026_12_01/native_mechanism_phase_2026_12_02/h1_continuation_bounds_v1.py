"""Exact affine bounds for existing h1 hull; no sampled arrangements or Lean run.

For R=C/g[k], certify L <= g[i]R <= U by bounds on the
affine numerators C*g[i]-L*g[k] and U*g[k]-C*g[i].
Conditional faces are stated separately in the mechanism derivation.
"""
from fractions import Fraction as F
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
source = json.loads((HERE.parent / 'batch6_caps_plane_record_v1.json').read_text())
lo = list(map(F, source['hull']['lo']))
hi = list(map(F, source['hull']['hi']))

def bound(terms):
    a = [F(0)] * 7
    for i,c in terms:
        a[i] += c
    return [sum(c*(lo[i] if c >= 0 else hi[i]) for i,c in enumerate(a)),
            sum(c*(hi[i] if c >= 0 else lo[i]) for i,c in enumerate(a))]

rows = []
def stage(name,C,k,intervals):
    for i,(L,U) in enumerate(intervals):
        low = bound([(i,C),(k,-L)])
        high = bound([(k,U),(i,-C)])
        assert low[0] >= 0 and high[0] >= 0, (name,i,low,high)
        rows.append(dict(stage=name,C=C,setter=k,reader=i,L=L,U=U,
                         lower_numerator_bounds=list(map(str,low)),
                         upper_numerator_bounds=list(map(str,high))))

# E is selected at the preceding step. Some readers cross clear/bad faces;
# broad intervals below isolate the only possible bad zones.
stage('E=9/g2',9,2,[(1,7),(7,9),(9,15),(9,15),(9,15),(15,23),(87,95)])
stage('E=17/g5',17,5,[(1,7),(7,9),(7,15),(9,15),(9,15),(17,23),(87,95)])
# E=17/g5 is selected only when E>=9/g2, making reader2 >=9.
# Competing opening times at E are dominated by reader1's opening.
comparisons = {}
for name,terms in {
    '9/g1 > 17/g5':[(5,9),(1,-17)],
    '9/g1 > 89/g6':[(6,9),(1,-89)],
    '17/g4 > 105/g6':[(6,17),(4,-105)],
}.items():
    b=bound(terms)
    assert b[0]>0,(name,b)
    comparisons[name]=list(map(str,b))
stage('F=9/g1',9,1,[(1,7),(9,15),(9,15),(9,15),(9,17),(17,23),(103,111)])
stage('G=105/g6',105,6,[(1,7),(7,15),(9,15),(9,15),(9,17),(17,23),(105,111)])
# G is consulted only when g4 was clear at F; then g6<35*g1/3,
# so reader1 is strictly above9 at G. Negative h1 forces reader4>15.
stage('terminal=17/g4',17,4,[(1,7),(9,15),(9,15),(9,15),(17,23),(17,23),(113,121)])
# Negative h1 makes terminal reader6 <119, hence in closed [113,119].

out=dict(status='exact affine inequalities; conditional logic independently reviewed separately; not Lean checked',
         source='../batch6_caps_plane_record_v1.json',hull=source['hull']|{'type_domain_audits':'omitted'},
         unconditional_bounds=rows,opening_comparisons=comparisons)
target=HERE/'h1_continuation_bounds_v1.json'
assert not target.exists(), 'versioned evidence must not be overwritten'
target.write_text(json.dumps(out,indent=2)+'\n')
print(f'{len(rows)} exact interval checks and {len(comparisons)} strict opening comparisons passed; {target}')
