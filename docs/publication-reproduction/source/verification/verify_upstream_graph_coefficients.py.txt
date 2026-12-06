#!/usr/bin/env python3
"""Fresh exact graph-coefficient regeneration, not a Lean proof oracle.
No archived code is executed. Bulk W and trace reconstruction are not included.
Usage: python verify_upstream_graph_coefficients.py PUBLICATION_BUNDLE.zip
"""
import hashlib, json, math, sys
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from sympy import QQ
from sympy.polys.rings import ring
BUNDLE='ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992'
ARCHIVE='997af26e1dcb009b7d0c6d579b729057b4910285756127b640456f4e5586096d'
MEMBER='characteristic-zero/archives/agent_5_cycle_195_four_slot_correction.zip'
PREFIX='agent5_cycle195_delivery/'
def check(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def verify(bundle):
    with bundle.open('rb') as f: check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle) as z: raw=z.read(MEMBER)
    check(sha(raw)==ARCHIVE,'upstream archive hash')
    with ZipFile(BytesIO(raw)) as z:
        hashes={}
        def read(name):
            p=PREFIX+name
            check(z.namelist().count(p)==1,'missing or duplicate '+name)
            b=z.read(p);hashes[name]=sha(b);return b
        def get(name): return json.loads(read(name))
        g=get('upstream/inputs/graph193.json');n=get('upstream/normalization.json')
        b=get('upstream/inputs/boundary-f189.json');sq=get('upstream/inputs/square193.json')
        expected=get('weights.json')
        lt=read('lin-graph.txt')
        R,A,T,z0,w=ring('A,T,z,w',QQ);F=R.to_field();a,t,zz,ww=F.gens
        def poly(entries):
            d={}
            for e,c in entries:
                check(len(e) in (4,5) and all(type(v) is int and v>=0 for v in e) and all(v==0 for v in e[4:]),'bad exponent')
                e=tuple(e[:4]);check(e not in d,'duplicate monomial')
                q=QQ(c);check(q!=0,'zero term');d[e]=q
            return R.from_dict(d)
        def rat(x):
            p,q=map(poly,x);check(bool(q),'zero denominator');return F(p)/F(q)
        def prod(xs):
            p=F.one
            for x in xs:p*=x
            return p
        gh=a*t*(a+1)*(a+t*t)
        diagonal=(8*a*t,8*a*t*(a+1),8*a*t*(a+1),8*a*(a+1))
        normalization=gh**4*prod(map(rat,n['column_scales']))*F(poly(sq['content']))
        normalization/=QQ(n['D_scale'])**2*F(poly(b['graph_den']))*prod(diagonal)
        phi=[F(poly(p))*normalization for p in b['prototype']]
        check(len(phi)==2 and phi==list(map(rat,expected['phi'])),'prototype')
        print('PASS two graph prototype coefficients',flush=True)
        chi=poly(n['odd_scales'][0]);check(chi==poly(n['odd_scales'][1]),'chi')
        def emit(ps):
            lines=[]
            for p in ps:
                lines.append(str(len(p)))
                for e,c in sorted(p.items()):
                    check(c.denominator==1,'nonintegral')
                    lines.append(' '.join(map(str,(0,0,*e,0,int(c)))))
            return ('\n'.join(lines)+'\n').encode('ascii')
        E=[[rat(x) for x in row] for row in g['E']]
        vals=[E[i][j]/E[1][j] for i in (0,2,3) for j in range(4)]
        for k in ('Ve','Vo'):
            mat,den=g[k];vals.extend(F(poly(x))/F(poly(den)) for row in mat for x in row)
        vals.append(1/rat(g['q0']));out=[chi]
        for p in vals:
            m=math.lcm(*(int(c.denominator) for q in (p.numer,p.denom) for c in q.values()))
            out.extend((p.numer*m,p.denom*m))
        check(emit(out)==lt,'linear graph text mismatch')
        print('PASS all exact linear graph coefficients',flush=True)
        return {'scope':'fresh graph prototype and linear coefficient regeneration; bulk inverse weights, W, and trace not regenerated','bundle_sha256':BUNDLE,'upstream_archive_sha256':ARCHIVE,'member_sha256':hashes,'prototype_coefficients':2,'linear_graph_fractions':len(vals),'linear_graph_polynomials':len(out),'linear_graph_monomials':sum(map(len,out)),'byte_identical_outputs':['lin-graph.txt'],'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1])),indent=2))
