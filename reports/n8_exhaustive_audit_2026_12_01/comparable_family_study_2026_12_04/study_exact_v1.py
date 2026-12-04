#!/usr/bin/env python3
"""Rules: 1,6,7,8,9,12,13,14,15,16,18,22.
Authorized report-only exact-rational comparable-family study.
[PROVISIONAL: covering] intersect_clear computes the window complement of
open InWay intervals, deciding SavedBandClearPoint for one tuple only.
No global existence assertion, physical-runner join, Lean run or proof edit.
All arithmetic, including resource accounting, uses integers or Fraction.
Outputs are exclusive-created: rerun with a NEW --out directory.
"""
import argparse
import gzip
import heapq
import itertools
import json
import time
from fractions import Fraction as F
from pathlib import Path

WINDOW = [(F(1), F(7)), (F(9), F(15))]

def ceilq(x):
    return -((-x.numerator) // x.denominator)

def floorq(x):
    return x.numerator // x.denominator

def intersect_clear(parts, d):
    """[PROVISIONAL: covering] exact single-reading complement intersection.
    Allowed bands are CLOSED [(8k+1)/d,(8k+7)/d]. In particular isolated
    shared boundary points survive. No length-based decision or pruning.
    """
    result = []
    for a, b in parts:
        lo = ceilq((d*a-7)/8)
        hi = floorq((d*b-1)/8)
        for k in range(lo, hi+1):
            left, right = max(a, F(8*k+1)/d), min(b, F(8*k+7)/d)
            if left <= right:
                result.append((left, right))
    return result

def full_clear(g):
    parts = WINDOW
    for d in sorted(set(g)):
        parts = intersect_clear(parts, d)
    return parts

def stats(parts):
    return {'empty': not parts, 'length': str(sum((b-a for a,b in parts), F(0))),
            'smallest': str(parts[0][0]) if parts else None,
            'components': len(parts)}

def distance(d, r):
    phase = d*r/8
    frac = phase-floorq(phase)
    return min(frac, 1-frac)

def active_mod(d, r):
    """Independent integer remainder implementation of strict InWay."""
    p = d*r
    rem = p.numerator % (8*p.denominator)
    return rem < p.denominator or rem > 7*p.denominator

def opening(d, r):
    return F(8*ceilq((d*r-1)/8)+1)/d

def cascade(g, parts, limit=10000):
    r = F(1)
    trace = []
    problems = []
    fix = None
    for n in range(limit+1):
        active = [i for i,d in enumerate(g) if active_mod(d,r)]
        lonely = all(distance(d,r) >= F(1,8) for d in g)
        entry = {'n': n, 'R': str(r), 'active_indices': active,
                 'active_readings': [str(g[i]) for i in active]}
        if not active:
            entry.update(target=str(r), setters=[], setter_readings=[], isMove=True)
            trace.append(entry)
            fix = r
            if not lonely:
                problems.append({'check':'a', 'at':str(r)})
            break
        if lonely:
            problems.append({'check':'c', 'at':str(r)})
        if n == limit:
            entry.update(target=None, setters=None, setter_readings=None, isMove=None)
            trace.append(entry)
            break
        openings = {i:opening(g[i],r) for i in active}
        target = max(openings.values())
        setters = [i for i in active if openings[i] == target]
        # Independent distance predicate and literal scaled nextOpening formula.
        actual_active = [i for i,d in enumerate(g) if distance(d,r) < F(1,8)]
        valid = (bool(setters) and all(i in actual_active for i in setters)
                 and any(target == F(8*ceilq(g[i]*r/8-F(1,8))+1)/g[i]
                         for i in actual_active)
                 and all(F(8*ceilq(g[i]*r/8-F(1,8))+1)/g[i] <= target
                         for i in actual_active))
        if not valid or actual_active != active or target <= r:
            problems.append({'check':'d', 'at':str(r), 'target':str(target)})
        entry.update(target=str(target), setters=setters,
                     setter_readings=sorted(set(str(g[i]) for i in setters)), isMove=valid)
        trace.append(entry)
        r = target
    if fix is not None and (not parts or fix != parts[0][0]):
        problems.append({'check':'b', 'fix':str(fix),
                         'expected':str(parts[0][0]) if parts else None})
    exceptions = []
    for problem in problems:
        if problem['check'] == 'b' and not parts and fix is not None:
            # Exact feature and forcing evidence, with no existence extrapolation.
            exceptions.append(dict(problem, feature='window clear set empty',
                forces={'fix_clear_distances':[str(distance(d,fix)) for d in g],
                        'fix_outside_window':not any(a<=fix<=b for a,b in WINDOW)},
                mechanism='same active maximum-opening mechanism; window-minimum comparison undefined',
                understood=True))
        else:
            exceptions.append(dict(problem, feature='failed exact comparison',
                forces='See trace and exact interval components',
                mechanism='NOT UNDERSTOOD', understood=False))
    return {'fix':str(fix) if fix is not None else None,
            'status':'fixed' if fix is not None else 'no fix within 10,000 steps',
            'steps':len(trace)-1, 'trace':trace, 'exceptions':exceptions,
            'checks':{'a':fix is not None and all(distance(d,fix)>=F(1,8) for d in g),
                      'b':None if fix is None or not parts else fix==parts[0][0],
                      'c':not any(p['check']=='c' for p in problems),
                      'd':not any(p['check']=='d' for p in problems)}}

def family(h,s):
    return (h[0]==s and all(a<=b for a,b in zip(h,h[1:])) and h[6]>51*s
            and h[5]>17*s and 3*h[4]<25*h[3] and h[5]<6*h[4]
            and h[6]<7*h[5] and h[6]<27*h[4] and h[6]<75*h[3])

def shell_prefixes(s,h4):
    # Enumeration: h4,h3,h2,h1,h5,h6 ascending; ties allowed.
    for h3 in range(max(s,3*h4//25+1),h4+1):
        for h2 in range(s,h3+1):
            for h1 in range(s,h2+1):
                yield (s,h1,h2,h3,h4)

def candidate_decision(prefix_parts,g):
    """Witness-only decision pruning. Returns recorded witness or full decision.
    Claim: SavedBandClearPoint for this tuple. No length comparisons.
    """
    for a,b in prefix_parts:
        for r in (a,(a+b)/2,b):
            if all(distance(d,r)>=F(1,8) for d in g):
                return False,r
    return not full_clear(g),None

def self_tests():
    tests=[]
    for values,expected in [((1,2,3,4,5,6,7),F(1)),
                            ((1,1,1,1,1,1,8),F(9,8)),
                            ((1,1,1,1,1,1,16),F(17,16))]:
        g=tuple(map(F,values)); p=full_clear(g); c=cascade(g,p)
        assert c['fix']==str(expected) and not c['exceptions']
        tests.append({'g':list(map(str,g)),'clear':stats(p),'cascade':c})
    # Endpoint-only intersections: d=1 is clear at 1 and 7, not at 8.
    assert intersect_clear([(F(1),F(1))],F(1)) == [(F(1),F(1))]
    assert intersect_clear([(F(7),F(9))],F(1)) == [(F(7),F(7)),(F(9),F(9))]
    # Independent endpoint/midpoint enumeration checks membership, not sampling
    # as a decision method: all changes occur at these rational endpoints.
    for values in ((1,2,3,4,5,6,7),(1,2,4,6,10,20,80)):
        g=tuple(map(F,values)); parts=full_clear(g)
        points={F(1),F(7),F(9),F(15)}
        for d in g:
            for k in range(-1,ceilq(15*d/8)+2):
                for sign in (-1,1):
                    r=F(8*k+sign)/d
                    if any(a<=r<=b for a,b in WINDOW): points.add(r)
        ordered=sorted(points)
        probes=ordered+[(a+b)/2 for a,b in zip(ordered,ordered[1:])]
        for r in probes:
            actual=any(a<=r<=b for a,b in WINDOW) and all(distance(d,r)>=F(1,8) for d in g)
            assert actual==any(a<=r<=b for a,b in parts)
    return {'tests':tests,'endpoint_checks':'passed','independent_event_partition_checks':'passed',
      'hand_derivations':[
       'AP (1,2,3,4,5,6,7): at R=1 phases i/8 for i=1..7; all distances >=1/8; fixes R=1.',
       '(1,1,1,1,1,1,8): R=1 has six phases 1/8 and top phase 1; only index 6 active. ceil((8*1-1)/8)=1, opening R=(8+1)/8=9/8. There six phases are 9/64 and top phase 9/8; distances 9/64 and 1/8, so fixes.',
       '(1,1,1,1,1,1,16): R=1 has six phases 1/8 and top phase 2; only index 6 active. ceil((16*1-1)/8)=2, opening R=(16+1)/16=17/16. There six phases are 17/128 and top phase 17/8; distances 17/128 and 1/8, so fixes.']}

def write_json(path,data):
    with path.open('x') as f: json.dump(data,f,indent=2); f.write('\n')

def run_dataset(out,label,s,max_h4,budget_ns):
    count=0; empties=[]; heap=[]; every=[]; completed=0; shells=[]
    started=time.monotonic_ns()
    rawpath=out/(label+'_tuples_v1.tsv.gz')
    # All primary rows have full metrics. No primary tuple is pruned.
    with rawpath.open('xb') as raw:
      with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0) as compressed:
        def emit(line): compressed.write((line+'\n').encode())
        emit('index\th0\th1\th2\th3\th4\th5\th6\tdenominator\tempty\tclear_length\tsmallest_R\tcomponents')
        for h4 in range(s,max_h4+1):
            before=count; shell_start=time.monotonic_ns()
            for pre in shell_prefixes(s,h4):
                pg=tuple(F(x,s) for x in pre)
                p5=full_clear(pg)
                for h5 in range(max(h4,17*s+1),6*h4):
                    p6=intersect_clear(p5,F(h5,s))
                    upper=min(7*h5,27*h4,75*pre[3])-1
                    for h6 in range(max(h5,51*s+1),upper+1):
                        h=pre+(h5,h6)
                        parts=intersect_clear(p6,F(h6,s))
                        st=stats(parts); count+=1
                        emit('\t'.join(map(str,(count,*h,s,int(st['empty']),st['length'],st['smallest'] or '',st['components']))))
                        rec=(count,h,st)
                        if not parts: empties.append(rec)
                        key=(-F(st['length']),-count,rec)
                        if len(heap)<200: heapq.heappush(heap,key)
                        elif key>heap[0]: heapq.heapreplace(heap,key)
                        if count%997==0: every.append(rec)
            completed=h4
            shell={'h4':h4,'g4':str(F(h4,s)),'count':count-before,'cumulative':count,
                   'elapsed_ns':time.monotonic_ns()-shell_start}
            shells.append(shell)
            print(json.dumps({'dataset':label,**shell}),flush=True)
            # Stop only after an entire shell, fixed budget set before results.
            if time.monotonic_ns()-started >= budget_ns: break
    lowest=[key[2] for key in sorted(heap, key=lambda x:(-x[0],-x[1]))]
    selected={}
    for group,records in [('empty',empties),('smallest_200',lowest),('every_997th',every)]:
        for idx,h,st in records:
            selected.setdefault(idx,{'h':h,'stats':st,'groups':[]})['groups'].append(group)
    failures=[]; fixed=0
    with (out/(label+'_cascades_v1.jsonl')).open('x') as f:
        for idx,rec in sorted(selected.items()):
            g=tuple(F(x,s) for x in rec['h']); parts=full_clear(g)
            c=cascade(g,parts)
            fixed+=c['fix'] is not None
            row={'index':idx,'h':rec['h'],'denominator':s,'g':list(map(str,g)),
                 'groups':rec['groups'],'clear':rec['stats'],'cascade':c}
            f.write(json.dumps(row)+'\n')
            for e in c['exceptions']: failures.append({'index':idx,'g':list(map(str,g)),**e})
    summary={'dataset':label,'denominator':s,'requested_h4_bound':max_h4,
       'computed_h4_bound':completed,'computed_g4_bound':str(F(completed,s)),
       'status':'all requested shells processed' if completed==max_h4 else 'PARTIAL',
       'count':count,'empty_count':len(empties),'empty_tuples':[
           {'index':i,'g':[str(F(x,s)) for x in h]} for i,h,st in empties],
       'selected_count':len(selected),'fixed_count':fixed,'exceptions':failures,
       'smallest_200_indices':[i for i,h,st in lowest],
       'every_997th_count':len(every),'shells':shells,
       'resource_policy':{'budget_ns':budget_ns,'stop':'after first whole shell reaching budget'},
       'enumeration':'h4,h3,h2,h1,h5,h6 ascending; 1-based index; ties in lengths broken by index'}
    write_json(out/(label+'_summary_v1.json'),summary)
    return summary

def compare_pruned(out,s,bound):
    """Both methods run on EVERY tuple of the stated whole smaller box.
    Candidate success skips full decision in pruned method only; the independent
    unpruned method still calculates it. Every pruning witness is recorded.
    """
    count=0; witnesses=0; empty_un=[]; empty_pr=[]; mismatches=[]
    with gzip.open(out/('comparison_s'+str(s)+'_witnesses_v1.tsv.gz'),'xt') as f:
        f.write('h0\th1\th2\th3\th4\th5\th6\tdenominator\twitness_R\n')
        for h4 in range(s,bound+1):
          for pre in shell_prefixes(s,h4):
            pg=tuple(F(x,s) for x in pre); p5=full_clear(pg)
            for h5 in range(max(h4,17*s+1),6*h4):
              p6=intersect_clear(p5,F(h5,s))
              for h6 in range(max(h5,51*s+1),min(7*h5,27*h4,75*pre[3])):
                h=pre+(h5,h6); g=pg+(F(h5,s),F(h6,s)); count+=1
                un=not intersect_clear(p6,g[-1])
                pr,r=candidate_decision(p5,g)
                if r is not None:
                    witnesses+=1
                    f.write('\t'.join(map(str,(*h,s,r)))+'\n')
                if un: empty_un.append(h)
                if pr: empty_pr.append(h)
                if un!=pr: mismatches.append(h)
    result={'denominator':s,'computed_h4_bound':bound,'computed_g4_bound':str(F(bound,s)),
      'requested_comparison_g4_bound':20,'count':count,'witness_pruned_count':witnesses,
      'unpruned_empty_count':len(empty_un),'pruned_empty_count':len(empty_pr),
      'unpruned_empty_list':empty_un,'pruned_empty_list':empty_pr,
      'mismatches':mismatches,'agrees':empty_un==empty_pr and not mismatches,
      'status':'requested comparison processed' if bound>=20*s else 'PARTIAL'}
    write_json(out/('comparison_s'+str(s)+'_v1.json'),result)
    return result

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--seconds-per-dataset',type=int,default=120)
    ap.add_argument('--integer-bound',type=int,default=60)
    ap.add_argument('--half-h4-bound',type=int,default=60)
    ap.add_argument('--comparison-h4-bound',type=int,default=6,
                    help='comparison uses min(this bound, delivered h4); request 40 for g4<=20 in both sets')
    args=ap.parse_args()
    assert args.seconds_per_dataset>0 and 1<=args.integer_bound<=60 and 2<=args.half_h4_bound<=60
    args.out.mkdir(parents=True,exist_ok=False)
    write_json(args.out/'self_tests_v1.json',self_tests())
    named=tuple(map(F,(1,2,4,6,10,20,80)))
    assert family(tuple(int(x) for x in named),1)
    parts=full_clear(named)
    write_json(args.out/'named_tuple_v1.json',{'g':list(map(str,named)),
      'family':True,'clear':stats(parts),'components':[(str(a),str(b)) for a,b in parts],
      'cascade':cascade(named,parts)})
    summaries=[]; comparisons=[]
    for label,s,limit in [('A',1,args.integer_bound),('C',2,args.half_h4_bound)]:
        summary=run_dataset(args.out,label,s,limit,args.seconds_per_dataset*1000000000)
        summaries.append(summary)
        comparisons.append(compare_pruned(args.out,s,min(summary['computed_h4_bound'],args.comparison_h4_bound)))
    write_json(args.out/'run_summary_v1.json',{'datasets':summaries,'comparisons':comparisons,
      'authorization':'user brief 2026-12-04 v4; this script only',
      'primary_pruning':'none: every primary row has the full clear-set metrics',
      'group_scope':'B and C cascade groups are relative to each delivered whole box when PARTIAL',
      'source_status':'definitions inspected; no Lean or checker executed',
      'physical_scope':'normalized readings only; no physical per-subject join asserted'})

if __name__=='__main__': main()
