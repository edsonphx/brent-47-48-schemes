#!/usr/bin/env python3
"""Independent reconstruction of the original 18 catalogue term maps.
Vertex matrices and cyclic order specify the gauge normalization. The
permutation and scalar values are computed from the marked input tables.
No Lean or historical archive executable is run.
Usage: python verify_catalogue_gauges.py BUNDLE.zip
"""
import hashlib,json,sys,math
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import numpy as np
import sympy as S
BUNDLE='ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992'
OUTER='characteristic-zero/archives/DPS48_ambient_marked_reduction.zip'
INNER='DPS48_ambient_marked_reduction/inputs/ambient-source.zip'
BASE='agent_5_cycle_001_ambient_germ_equivalence/'
MAP=BASE+'historical/brent-frontier-cycle91/dps48-catalogue-maps.json'
SCAN=BASE+'cycle120/full_lift_inputs/scan-inputs.npz'
SPEC=BASE+'cycle120/full_lift_inputs/scan-inputs.json'
PINS={OUTER:'4b7e89022fa2dfbfbae6cd9c0b390e02d9dfd9fea60e0e510a2b6e5fae5fbb50',INNER:'a59da6cf61e5e4d5d9feda5395cf30d18a4ae88848fb6fb291299251351915e8',MAP:'f86a16bec82904ee36c0e9299093ee375d0ad115787f6aeec6ef990ce9d8fe26',SCAN:'830f6d9b4306522263b8ad4d7dfefec5ff6cddc3720e79162f06709c889c88de',SPEC:'4ab63c5efc772888f443c598a5cbb7b9354b2440bde85643e73d569d1af1375c'}
def check(ok,msg):
    if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def read(z,n):
    check(z.namelist().count(n)==1,'member '+n);b=z.read(n);check(sha(b)==PINS[n],'hash '+n);return b
def cyclic(a,s,m):
    A=S.Matrix(4,4,[int(x) for x in a[s,m]]);return A.T if m==2 else A
def normalized(A):
    k=next((x for x in A if x),None);check(k is not None,'zero factor');return tuple(x/k for x in A)
def scalar(A,B):
    k=next(i for i,x in enumerate(A)if x);q=B[k]/A[k];check(q!=0 and q*A==B,'scalar transport');return q
def verify(bundle):
    with bundle.open('rb') as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle)as z:raw=read(z,OUTER)
    with ZipFile(BytesIO(raw))as z:raw=read(z,INNER)
    with ZipFile(BytesIO(raw))as z:maps=json.loads(read(z,MAP));spec=json.loads(read(z,SPEC));raw=read(z,SCAN)
    out={}
    with np.load(BytesIO(raw),allow_pickle=False)as data:
        source=data['rational'];check(source.shape==(48,3,16),'source shape');check(len(maps)==18,'map inventory')
        for n,v in maps.items():
            target=data[n];G=list(map(S.Matrix,v['vertex_matrices']));order=v['order'];check(order in ([0,1,2],[1,2,0],[2,0,1]) and len(G)==3 and all(g.shape==(4,4) and g.det()!=0 for g in G),'gauge normalization')
            inv=[g.inv()for g in G];t=[[cyclic(target,s,m)for m in range(3)]for s in range(48)];keys={}
            for s,row in enumerate(t):
                k=tuple(map(normalized,row));check(k not in keys,'nonunique normalized target term');keys[k]=s
            perm=[];sc=[]
            for s in range(48):
                row=[G[m]*cyclic(source,s,order[m])*inv[(m+1)%3]for m in range(3)];p=keys[tuple(map(normalized,row))];perm.append(p);sc.append([str(scalar(a,b))for a,b in zip(row,t[p],strict=True)])
            check(sorted(perm)==list(range(48)) and perm==v['term_permutation'],'term permutation');check(sc==v['scalars'],'scalar table '+n);check(all(math.prod(map(S.Rational,row))==S.Rational(spec[n]['target_scale'],16)for row in sc),'tensor scale')
            canonical=[order,perm,v['vertex_matrices'],sc];digest=sha(json.dumps(canonical,separators=(',',':')).encode());out[n]={'sha256':digest,'order':order,'permutation':perm,'vertex_matrices':v['vertex_matrices'],'scalars':sc};print('PASS',n,digest,file=sys.stderr)
    return {'scope':'18 original catalogue permutations and scalar tables regenerated from original tables, fixed archive vertex gauges and mode order; vertex gauges are not independently discovered','bundle_sha256':BUNDLE,'member_sha256':PINS,'maps':out,'matrix_equalities':18*48*3,'matrix_coordinates':18*48*3*16,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    print(json.dumps(verify(Path(sys.argv[1])),indent=2))
