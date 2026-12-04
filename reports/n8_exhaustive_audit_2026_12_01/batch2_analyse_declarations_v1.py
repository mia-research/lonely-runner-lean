"""Analyse exact exported declaration edges; imported module lists are not these edges."""
from pathlib import Path
import json,collections
OUT=Path(__file__).resolve().parent
manifest=json.loads((OUT/'batch2_declaration_export_manifest_v2.json').read_text())
assert manifest['status']=='checked' and manifest['json_parse_errors']==[]
nodes={}
for line in (OUT/'batch2_declaration_direct_dependencies_v2.jsonl').open():
    row=json.loads(line)
    assert row['name'] not in nodes
    nodes[row['name']]=row
targets=json.loads((OUT/'batch2_declaration_selected_types_v2.json').read_text())
assert len(targets)==12
anchor=['Fresh.LandingRule.landing_rule','Fresh.LandingRule.landing_isLeast','Fresh.LandingCert.landing_cert','Fresh.LandingCert.landing_cert_alive','Fresh.LandingCert.reading_dev','Fresh.LandingCert.iso_iff_readings']
result=[];unexpected=[];missing=[]
for t in targets:
    name=t['name']; todo=[name];seen=set();foreign=set()
    assert name in nodes
    while todo:
        n=todo.pop()
        if n in seen:continue
        if n not in nodes:
            foreign.add(n)
            # Every imported Fresh declaration reached by the exporter should have a row.
            if n.startswith('Fresh.') or n.startswith('_private.Fresh.'):missing.append({'root':name,'missing_local':n})
            continue
        seen.add(n);todo.extend(nodes[n]['direct_constants'])
    extra=set(t['axioms'])-{'propext','Classical.choice','choice','Quot.sound'}
    if extra:unexpected.append({'root':name,'axioms':sorted(extra)})
    result.append({'root':name,'actual_type':t['type'],'axioms':t['axioms'],'local_declaration_closure_size':len(seen),'local_module_closure':sorted(set(nodes[n]['module'] for n in seen)),'landing_anchors':{a:a in seen for a in anchor},'local_constants':sorted(seen),'foreign_boundary_constants':sorted(foreign)})
summary={'status':'checked_selected_declaration_closures','edge_direction':'declaration -> constants referenced in its type or value, plus inductive/recursor links from Lean utility','exported_local_declarations':len(nodes),'selected_roots':len(result),'missing_fresh_rows':missing,'unexpected_selected_axioms':unexpected,'boundary':'External constants are recorded but their declarations are not independently exported or rebuilt; selected axioms collected by Lean. Ordinary premises are in actual_type and source-domain audit.','roots':result}
(OUT/'batch2_declaration_closure_analysis_v1.json').write_text(json.dumps(summary,indent=2))
print(json.dumps({'local_declarations':len(nodes),'roots':[{'root':r['root'],'closure':r['local_declaration_closure_size'],'uses_landing_cert':r['landing_anchors']['Fresh.LandingCert.landing_cert'],'uses_landing_cert_alive':r['landing_anchors']['Fresh.LandingCert.landing_cert_alive']} for r in result],'missing_fresh_rows':missing,'unexpected_selected_axioms':unexpected},indent=2))
assert not missing and not unexpected
