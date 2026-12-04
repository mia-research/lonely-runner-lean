#!/usr/bin/env python3
"""Rules: 8,14,15,18. Independent count/record validation, no cascade runs.
Counts authorized family by integer summation; reads delivered rows only.
Run after study_exact_v1.py exits. New output directory required for reruns.
"""
import argparse
import csv
import gzip
import json
from fractions import Fraction as F
from pathlib import Path

def expected_shell(s,h4):
    count=0
    for h3 in range(max(s,3*h4//25+1),h4+1):
        n=h3-s+1
        lower_choices=n*(n+1)//2
        tail_choices=sum(max(0,min(7*h5,27*h4,75*h3)-max(h5,51*s+1))
                         for h5 in range(max(h4,17*s+1),6*h4))
        count+=lower_choices*tail_choices
    return count

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('directory',type=Path); args=ap.parse_args()
    root=args.directory; output={}
    for label,s in [('A',1),('C',2)]:
        summary=json.loads((root/(label+'_summary_v1.json')).read_text())
        bound=summary['computed_h4_bound']
        shell_counts={h4:expected_shell(s,h4) for h4 in range(s,61)}
        seen=0; empty=[]; smallest=[]; counts={}; named=0
        with gzip.open(root/(label+'_tuples_v1.tsv.gz'),'rt') as f:
            for row in csv.DictReader(f,delimiter='\t'):
                seen+=1; assert int(row['index'])==seen
                h=tuple(int(row['h'+str(i)]) for i in range(7)); den=int(row['denominator'])
                assert den==s and h[0]==s and all(a<=b for a,b in zip(h,h[1:]))
                assert h[6]>51*s and h[5]>17*s and 3*h[4]<25*h[3]
                assert h[5]<6*h[4] and h[6]<min(7*h[5],27*h[4],75*h[3])
                counts[h[4]]=counts.get(h[4],0)+1
                length=F(row['clear_length']); assert length>=0
                assert (int(row['components'])==0)==bool(int(row['empty']))
                if int(row['empty']):
                    assert not row['smallest_R'] and length==0
                    empty.append(seen)
                else:
                    r=F(row['smallest_R']); assert 1<=r<=7 or 9<=r<=15
                    for hi in h:
                        x=F(hi,s)*r/8; frac=x-x.numerator//x.denominator
                        assert min(frac,1-frac)>=F(1,8)
                smallest.append((length,seen))
                if len(smallest)>400: smallest=sorted(smallest)[:200]
                named+=s==1 and h==(1,2,4,6,10,20,80)
        assert seen==summary['count']==sum(v for k,v in shell_counts.items() if k<=bound)
        assert all(counts.get(k,0)==v for k,v in shell_counts.items() if k<=bound)
        assert len(empty)==summary['empty_count']
        assert [idx for length,idx in sorted(smallest)[:200]]==summary['smallest_200_indices']
        selected=set(empty)|set(summary['smallest_200_indices'])|set(range(997,seen+1,997))
        found=set(); exceptions=[]; fixed=0
        with (root/(label+'_cascades_v1.jsonl')).open() as f:
            for line in f:
                row=json.loads(line); idx=row['index']; assert idx in selected and idx not in found
                found.add(idx); c=row['cascade']; fixed+=c['fix'] is not None
                assert not c['exceptions']
                assert all(c['checks'].values())
                assert c['fix']==row['clear']['smallest']
        assert found==selected and len(found)==summary['selected_count']
        output[label]={'requested_h4_bound':60,'requested_total_tuple_count':sum(shell_counts.values()),
          'delivered_h4_bound':bound,'delivered_count':seen,'checked_rows':seen,
          'selected_rows_checked':len(found),'fixed_count':fixed,'named_tuple_rows_in_box':named,
          'whole_shell_counts':shell_counts,'status':'passed'}
    with (root/'independent_record_verification_v1.json').open('x') as f:
        json.dump(output,f,indent=2); f.write('\n')
    print(json.dumps(output))

if __name__=='__main__': main()
