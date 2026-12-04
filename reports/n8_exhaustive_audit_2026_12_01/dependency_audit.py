"""Read census ledger; static dependency candidates, never a kernel verdict."""
from pathlib import Path
import collections
import json
import sqlite3

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]
con = sqlite3.connect(f'file:{OUT / "audit.sqlite"}?mode=ro', uri=True)
con.row_factory = sqlite3.Row
files = [dict(r) for r in con.execute('select * from files')]
by_surface = collections.defaultdict(dict)
by_id = {r['id']: r for r in files}
for r in files:
    by_surface[r['surface']][r['module']] = r
imports = collections.defaultdict(list)
for fid, imp in con.execute('select file_id, imported from imports'):
    imports[fid].append(imp)
results = {}
for surface, modules in by_surface.items():
    missing = []
    external = collections.Counter()
    graph = {}
    for name, f in modules.items():
        local = []
        for imp in imports[f['id']]:
            prefix = imp.split('.')[0]
            expected = 'LonelyRunner' if surface == 'original' else 'Fresh'
            if prefix == expected:
                if imp in modules:
                    local.append(imp)
                else:
                    op = Path(f['olean_path']).parents[len(name.split('.'))-1] / (imp.replace('.', '/') + '.olean')
                    missing.append({'consumer':name,'import':imp,'olean_candidate':str(op),'olean_exists':op.exists()})
            else:
                external[prefix] += 1
        graph[name] = local
    # Kahn's algorithm reports cycle candidates without recursive stack limits.
    count = {n:len(set(ds)) for n,ds in graph.items()}
    consumers = collections.defaultdict(list)
    for n, ds in graph.items():
        for d in set(ds): consumers[d].append(n)
    ready = collections.deque(n for n,c in count.items() if c == 0)
    order = []
    while ready:
        n=ready.popleft(); order.append(n)
        for c in consumers[n]:
            count[c]-=1
            if count[c] == 0: ready.append(c)
    cycle_or_dependent = [n for n,c in count.items() if c]
    results[surface] = {'files':len(modules),'edges':sum(map(len,graph.values())),
        'missing_local_source':missing,'external_import_prefixes':dict(external),
        'cycle_or_cycle_dependent_modules':cycle_or_dependent,
        'topological_order_count':len(order),'source_without_olean':sum(f['olean_size'] is None for f in modules.values())}
    (OUT / f'{surface}_dependency_graph.json').write_text(json.dumps(graph,indent=2))
    (OUT / f'{surface}_topological_order.json').write_text(json.dumps(order,indent=2))
same_hash = collections.defaultdict(list)
for f in files: same_hash[f['sha256']].append({'surface':f['surface'],'module':f['module'],'path':f['path']})
dups = [v for v in same_hash.values() if len(v)>1]
cross = []
for m, a in by_surface['nested_fresh'].items():
    b=by_surface['fresh'].get(m)
    if b: cross.append({'module':m,'same_sha256':a['sha256']==b['sha256'],'paths':[a['path'],b['path']]})
(OUT/'dependency_summary.json').write_text(json.dumps({'status':'static_dependency_scan_not_compiler_resolution','surfaces':results,'identical_source_groups':len(dups),'nested_active_comparisons':cross},indent=2))
(OUT/'identical_source_groups.json').write_text(json.dumps(dups,indent=2))
print(json.dumps({k:{'files':v['files'],'missing_local_source':len(v['missing_local_source']),'cycle_or_dependent':len(v['cycle_or_cycle_dependent_modules']),'source_without_olean':v['source_without_olean']} for k,v in results.items()},indent=2))
