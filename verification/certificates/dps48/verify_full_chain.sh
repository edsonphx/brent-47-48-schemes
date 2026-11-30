#!/usr/bin/env bash
set -euo pipefail
# Usage: bash verify_full_chain.sh ARCHIVE_DIR OUTPUT_DIR [JOBS] [STAGE ...]
# Use a new OUTPUT_DIR for zero-cache replay. An existing directory resumes
# only hash-verified checkpoints. AUDIT_STAGE_TIMEOUT limits each subprocess.
HERE=$(cd "$(dirname "$0")" && pwd)
python3 - "$HERE" "${1:?archive directory}" "${2:?output directory}" "${3:-2}" "${@:4}" <<'PY'
import sys, pathlib, os, hashlib, subprocess, zipfile, concurrent.futures, shutil, json, fcntl, signal
here, archives, out = map(lambda p:pathlib.Path(p).resolve(),sys.argv[1:4]); jobs=int(sys.argv[4]); assert jobs>0
out.mkdir(parents=True,exist_ok=True)
lock=(out/'run.lock').open('a'); fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
logs=out/'logs';logs.mkdir(exist_ok=True); work=out/'work';work.mkdir(exist_ok=True)
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
expected={name: h for h,name in (line.split('  ',1) for line in (here/'ARCHIVES.sha256').read_text().splitlines())}
for name,h in expected.items():
 if sha(archives/name)!=h: raise RuntimeError('Archive hash mismatch: '+name)
for name in ('ARCHIVES.sha256','verify_full_chain.sh'):
 dst=out/name
 if dst.exists() and sha(dst)!=sha(here/name):raise RuntimeError('Resume input differs: '+name)
 if not dst.exists():shutil.copyfile(here/name,dst)
stages=[]
def add(name,archive,root,cmd):stages.append((name,'DPS48_'+archive,root,cmd))
add('direct','direct_boundary_closure','DPS48_direct_boundary_closure','bash reproduce.sh')
add('relative-source','actual_anchor_relative_closure','','(cd graph_source; python3 graph_regenerate.py graph; python3 graph_regenerate.py source; python3 graph_regenerate.py donor; for i in 0 1 2 3; do python3 eta_regenerate.py "$i"; done; python3 eta_regenerate.py combine; python3 graph_regenerate.py mapstage; python3 export_graph.py; cmp graph_input.txt ../relative_source/graph_input.txt)')
add('relative-anchor','actual_anchor_relative_closure','','(cd relative_source; python3 actual_anchor_source.py); python3 verify_actual_pencils.py; python3 verify_anchor.py spectral; python3 verify_universal.py; python3 verify_riccati.py')
add('relative-spectral','actual_anchor_relative_closure','','(cd spectral/reference_groups; g++ -O2 -std=c++17 exact_alternate.cpp -lgmpxx -lgmp -o exact_alternate; python3 audit9.py); (cd spectral; python3 verify_frame.py; python3 verify_normal.py)')
add('generic-targets','actual_anchor_relative_closure','','cd spectral/reference_groups; python3 symbolic_targets.py')
add('ordered','aggregate_image_transfer','aggregate_image_transfer','python3 verify.py; python3 verify_generic.py')
for stage in ('ambient','graph','marked'):add(stage,'ambient_marked_reduction','DPS48_ambient_marked_reduction','bash reproduce.sh '+stage)
for stage in ('polynomial','rank'):add('nonlinear-'+stage,'nonlinear_compatibility_certificate','DPS48_nonlinear_compatibility_certificate','bash reproduce.sh '+stage)
add('division','donor_division_and_odd_jet_certificate','dps48-division-odd-certificate','bash reproduce.sh')
add('reference','reference_binding_audit','DPS48_reference_binding','bash reproduce.sh')
add('residual','residual_closure_audit','DPS48_residual_closure_audit','bash reproduce.sh')
add('boundary-map','boundary_transfer_certificate','DPS48_marked_geometry_audit','bash reproduce.sh')
add('provenance','four_slot_provenance_audit','DPS48_four_slot_provenance_audit','bash reproduce.sh')
add('source-bridge','source_composition_audit','DPS48_source_composition_audit','python3 verify_source_bridge.py; python3 verify_ruling.py')
add('source-donor','source_composition_audit','DPS48_source_composition_audit','cd donor; bash reproduce.sh source-binding; bash reproduce.sh build; for i in 0 1 2 3 4; do bash reproduce.sh generic "$i"; done; bash reproduce.sh generic-negative')
add('donor-words','exact_verification_supplement','','bash verify.sh donors')
add('exact-extra','exact_verification_supplement','','bash verify.sh')
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1');env.pop('PYTHONOPTIMIZE',None)
def record(stage,status):
 name,archive,root,cmd=stage
 return {'stage':name,'archive':archive+'.zip','archive_sha256':expected[archive+'.zip'],'command':cmd,'runner_sha256':sha(here/'verify_full_chain.sh'),'log_sha256':sha(logs/(name+'.log')),'exit':status}
def completed(stage):
 name=stage[0]
 try:return json.loads((logs/(name+'.checkpoint.json')).read_text())==record(stage,0) and (logs/(name+'.exit')).read_text().strip()=='0'
 except (FileNotFoundError,ValueError):return False
def run(stage):
 name,archive,root,cmd=stage; p=work/name; log=logs/(name+'.log'); status=1
 if p.exists():shutil.rmtree(p)
 p.mkdir()
 (logs/(name+'.checkpoint.json')).unlink(missing_ok=True);(logs/(name+'.exit')).unlink(missing_ok=True)
 try:
  with zipfile.ZipFile(archives/(archive+'.zip')) as z:
   bad=z.testzip();assert bad is None,bad;z.extractall(p)
  with log.open('wb') as f:
   f.write(('STAGE '+name+'\nCOMMAND '+cmd+'\n').encode());f.flush()
   manifest='SHA256SUMS.txt' if archive=='DPS48_exact_verification_supplement' else 'SHA256SUMS'
   process=subprocess.Popen(['bash','-c','set -euo pipefail; ulimit -c 0; sha256sum -c '+manifest+'; '+cmd],cwd=p/root,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
   try:status=process.wait(timeout=float(os.environ.get('AUDIT_STAGE_TIMEOUT','0')) or None)
   except subprocess.TimeoutExpired:
    os.killpg(process.pid,signal.SIGKILL);process.wait();status=124;f.write(b'\nAUDIT TIMEOUT\n')
 except Exception as e:
  with log.open('a') as f:f.write(repr(e)+'\n')
  status=1
 (logs/(name+'.exit')).write_text(str(status)+'\n')
 checkpoint=logs/(name+'.checkpoint.json');temp=checkpoint.with_suffix('.tmp');temp.write_text(json.dumps(record(stage,status),sort_keys=True)+'\n');temp.replace(checkpoint)
 print(name,'exit',status,flush=True);return name,status
names=set(sys.argv[5:]);assert names<=set(x[0] for x in stages),names
(out/'AUDIT_RECEIPT.sha256').unlink(missing_ok=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:list(pool.map(run,[s for s in stages if (not names or s[0] in names) and not completed(s)]))
result={s[0]:0 if completed(s) else 'incomplete' for s in stages}
(out/'status.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
files=[out/'ARCHIVES.sha256',out/'verify_full_chain.sh',out/'status.json']+sorted(p for p in logs.iterdir() if p.is_file() and not p.name.endswith('.tmp'))
name='AUDIT_RECEIPT.sha256' if all(v==0 for v in result.values()) else 'INCOMPLETE_RECEIPT.sha256'
(out/name).write_text(''.join(f'{sha(p)}  {p.relative_to(out)}\n' for p in files))
subprocess.run(['sha256sum','-c',name],cwd=out,check=True)
sys.exit(0 if all(v==0 for v in result.values()) else 2)
PY
