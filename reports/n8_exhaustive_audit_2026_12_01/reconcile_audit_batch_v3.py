"""Reconcile a completed bounded batch into the frozen audit ledger, no compiler."""
from pathlib import Path
import json,sqlite3,re,sys,datetime
P=Path(__file__).resolve().parent;batch=int(sys.argv[1]);assert batch in (6,7,8,9)
def read(n):return json.loads((P/n).read_text())
def write_new(n,d):
 f=P/n;assert not f.exists();f.write_text(json.dumps(d,indent=2)+'\n')
f=read('fresh_isolated_replay_v3.json');o=read('original_isolated_replay_v2.json');r=read(f'batch{batch}_replay_progress_v1.json');initial=read(f'batch{batch}_initial_replay_snapshot_v1.json')
assert r['status']=='stopped_at_recorded_boundary'
checked={m for m,v in f['modules'].items() if v['status']=='checked'};start={m for m,v in initial['modules'].items() if v['status']=='checked'}
assert checked-start==set(r['new_checked_modules'])
foot=[]
for m,v in f['modules'].items():
 if v['status']!='checked':continue
 text=Path(v['log']).read_text()
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text):foot.append(dict(module=m,declaration=name,axioms=[a.strip() for a in ax.split(',') if a.strip()],log=v['log']))
unexpected=[x for x in foot if set(x['axioms'])-{'propext','choice','Classical.choice','Quot.sound'}]
write_new(f'batch{batch}_fresh_axiom_footprints_v1.json',dict(scope='Printed footprints from successful controlled source replay logs only; ordinary premises and unprinted declarations separate',printed_footprints=len(foot),unexpected_axioms=unexpected,footprints=foot))
c=sqlite3.connect(P/'audit.sqlite')
for surface,manifest in [('fresh',f),('original',o)]:
 for m,v in manifest['modules'].items():
  c.execute('update workitems set status=?,evidence=? where scope=? and item=? and check_kind=?',(v['status'],('fresh_isolated_replay_v3.json' if surface=='fresh' else 'original_isolated_replay_v2.json'),surface,m,'clean_replay'))
c.commit()
counts=dict(c.execute("select status,count(*) from workitems where check_kind='clean_replay' group by status"))
assert c.execute('select count(*) from files').fetchone()[0]==23249
assert counts.get('checked',0)==len(checked)+sum(v['status']=='checked' for v in o['modules'].values())
assert sum(counts.values())==23249
v=dict(status='scoped_consistency_checks_passed',observed_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),batch=batch,new_clean_modules=len(r['new_checked_modules']),fresh_clean_modules=len(checked),original_clean_modules=sum(x['status']=='checked' for x in o['modules'].values()),cumulative_clean_modules=counts.get('checked',0),checker_closure_checked=f['closure_checked'],checker_closure_total=f['closure_size'],checker_closure_remaining=f['closure_size']-f['closure_checked'],baseline_replay_status_counts=counts,printed_fresh_footprints=len(foot),unexpected_printed_axioms=unexpected,stop_reason=r['stop_reason'],batch_replay_seconds=r['seconds'],nonchecked_manifest_records={m:x['status'] for m,x in f['modules'].items() if x['status']!='checked'},boundary='Frozen23249source baseline; source-delta admission and reference-only probes do not increment fresh replay counts. Pinned external compiler/packages trusted; fullaudit open.')
write_new(f'batch{batch}_verification_v1.json',v);print(json.dumps(v,indent=2))
