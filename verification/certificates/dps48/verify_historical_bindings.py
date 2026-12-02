#!/usr/bin/env python3
"""Check source bindings across the archived proof, relative source and final verifiers.
These checks verify provenance, not polynomial identities. No extracted working cache.
"""
from zipfile import ZipFile
from pathlib import Path
from io import BytesIO
import hashlib,json,sys
p=Path(sys.argv[1]); sha=lambda b:hashlib.sha256(b).hexdigest()
expected={'agent_5_cycle_195_four_slot_correction.zip':'997af26e1dcb009b7d0c6d579b729057b4910285756127b640456f4e5586096d','cycle195i_dim150.zip':'a419214755e1f9ebbcaae5a2942ea21ac19dc8366037c7c9625364cda99cd487','C738-C740-certificate.zip':'dd4d399b6545e620e2fad15ae4ee96560aefc6bcf207789710d999be58b51a08'}
for n,h in expected.items():
 with (p/n).open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==h,n
 print(h,n)
D=ZipFile(p/'DPS48_donor_division_and_odd_jet_certificate.zip'); N=ZipFile(p/'DPS48_nonlinear_compatibility_certificate.zip'); S=ZipFile(p/'DPS48_actual_anchor_relative_closure.zip'); V=ZipFile(p/'DPS48_four_slot_provenance_audit.zip'); X=ZipFile(p/'DPS48_exact_verification_supplement.zip'); R=ZipFile(p/'DPS48_reference_binding_audit.zip')
with ZipFile(p/'agent_5_cycle_195_four_slot_correction.zip') as z,ZipFile(p/'cycle195i_dim150.zip') as h,ZipFile(p/'C738-C740-certificate.zip') as c:
 prefix='agent5_cycle195_delivery/'; k='cycle195i_dim150/'; dp='dps48-division-odd-certificate/'; np='DPS48_nonlinear_compatibility_certificate/'; vp='DPS48_four_slot_provenance_audit/'
 assert sha(h.read(k+'upstream/agent_5_cycle_195_four_slot_correction.zip'))==expected['agent_5_cycle_195_four_slot_correction.zip']
 names=[n for n in D.namelist() if n.startswith(dp+'odd-jet/') and n.endswith(('.txt','.log'))]
 assert len(names)==23
 for n in names:
  name=n.removeprefix(dp+'odd-jet/');assert D.read(n)==z.read(prefix+name)==h.read(k+'jet/'+name),name
 print('PASS original four-slot/195-I odd jet inputs',len(names))
 items=[(n,n.removeprefix(dp+'division/'))for n in D.namelist() if n.startswith(dp+'division/eta/') and n.endswith('.txt')]+[(n,n.removeprefix(dp+'division/agent5_cycle195_delivery/'))for n in D.namelist() if n.startswith(dp+'division/agent5_cycle195_delivery/Z/') and n.endswith('.txt')]+[(dp+'division/agent5_cycle195_delivery/eta-factors.txt','eta-factors.txt'),(dp+'division/odd_input.txt','upstream/odd_input.txt'),(dp+'division/adj_input.txt','upstream/adj_input.txt')]
 assert len(items)==71
 for n,name in items:assert D.read(n)==z.read(prefix+name),name
 print('PASS original four-slot division inputs',len(items))
 for i in range(4):assert S.read(f'source_inputs/correction/eta/{i}.txt')==z.read(prefix+f'eta/{i}.txt')
 assert S.read('source_inputs/correction/upstream/adj_input.txt')==z.read(prefix+'upstream/adj_input.txt')
 print('PASS relative evaluator correction input and donor adjugate binding')
 assert N.read(np+'rank/rational-input.txt')==h.read(k+'rank/rational-input.txt')
 for a in ['cycle195g_cross_closure','cycle195h_odd_boundary']:
  with ZipFile(BytesIO(h.read(k+'upstream/'+a+'.zip'))) as inner:assert inner.read(a+'/rational-input.txt')==N.read(np+'rank/rational-input.txt')
 print('PASS 195-I, cross, odd-boundary rank-operator input')
 with ZipFile(BytesIO(h.read(k+'upstream/cycle195c_quotient.zip'))) as cq,ZipFile(BytesIO(c.read('C203.zip'))) as cr,ZipFile(BytesIO(c.read('C734-C737-replay.zip'))) as gr:
  qbase='cycle195c_quotient/c195b_vertex_handoff/';rbase='cycle203_normal_reduction/inputs/c195b_vertex_handoff/';base='c192/cycle191/cycle190/'
  for name in ['source160.json','graph162.json','weighted-skew189.json']:
   assert cq.read(qbase+base+name)==cr.read(rbase+base+name)==S.read('source_inputs/'+name),name
  for i in range(4):assert cq.read(qbase+f'c195/eta/{i}.txt')==cr.read(rbase+f'c195/eta/{i}.txt')==S.read(f'source_inputs/correction/eta/{i}.txt')
  assert cq.read(qbase+'c195/upstream/adj_input.txt')==cr.read(rbase+'c195/upstream/adj_input.txt')==S.read('source_inputs/correction/upstream/adj_input.txt')
  for new,old in [('source.json','source160.json'),('graph.json','graph162.json')]:
   assert gr.read('C734-C737/generic/'+old)==S.read('source_inputs/'+old)==S.read('spectral/reference_groups/generic/'+new)==X.read('spectral/reference_groups/generic/'+new),old
  assert gr.read('C734-C737/inputs/small_sources.json')==S.read('spectral/reference_groups/inputs/small_sources.json')
 print('PASS generic source/graph, four corrections, adjugate, and actual spectral anchor cross-bindings')
 prov=json.loads(z.read(prefix+'PROVENANCE.json'));raw=z.read(prefix+'provenance/'+prov['archive']);assert sha(raw)==prov['sha256']
 with ZipFile(BytesIO(raw)) as up:
  for m in prov['members']:
   raw=up.read(m['member'])
   if 'nested_member' in m:
    with ZipFile(BytesIO(raw)) as zz:raw=zz.read(m['nested_member'])
   assert sha(raw)==m['sha256'] and raw==z.read(prefix+m['local']),m['local']
 print('PASS original four-slot provenance records',len(prov['members']))
print('PASS historical bindings')
