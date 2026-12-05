#!/usr/bin/env python3
"""Regenerate all four graph-rational eta matrices, at the archive's fixed
normalization. The selected Y inputs have a separate regeneration stage.
No archived code, Lean invocation, or specialization is used.
Usage: python verify_eta_coefficients.py PUBLICATION_BUNDLE.zip
"""
import hashlib,json,math,sys
from fractions import Fraction
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from verify_inverse_weights import BUNDLE,ARCHIVE,MEMBER,PREFIX,check,sha,integer,rat,ONE,A,Packing,dims,bound,deg,recover,equal
from verify_trace_selector import parse_polys,graph_only

def fractions(raw,count):
    ps=[graph_only(x) for x in parse_polys(raw)]
    check(len(ps)==2*count,'fraction count')
    out=list(zip(ps[::2],ps[1::2],strict=True))
    check(all(d for n,d in out),'zero denominator')
    return out

def regenerate(expr,den,old):
    n,d=old
    q=recover([(sg,fs+[d]) for sg,fs in expr],den,deg(n),max(map(abs,n.values()),default=0))
    check(q==n,'coefficient mismatch')
    return q,d

def verify(bundle):
    with bundle.open('rb') as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle) as z:
        check(z.namelist().count(MEMBER)==1,'archive inventory')
        raw=z.read(MEMBER)
    check(sha(raw)==ARCHIVE,'archive hash')
    with ZipFile(BytesIO(raw)) as z:
        hashes={}
        def read(n):
            p=PREFIX+n;check(z.namelist().count(p)==1,'member inventory '+n)
            b=z.read(p);hashes[n]=sha(b);return b
        G=json.loads(read('upstream/inputs/graph193.json'))
        raw=[p for row in G['Vo'][0] for p in row]+[G['Vo'][1]]
        check(len(raw)==5,'Vo matrix shape')
        lcm=math.lcm(*(Fraction(c).denominator for p in raw for e,c in p))
        v00,v01,v10,v11,vd=[integer([[e,str(Fraction(c)*lcm)]for e,c in p])for p in raw]
        qn,qd=rat(G['q0'])
        # B = Vo * [[0,-A],[1,0]], with determinant A*det(Vo).
        # A*q0*B^{-1} = q0*vd*adj(Bnumerator)/det(Vnumerator).
        den=[(1,[qd,v00,v11]),(-1,[qd,v01,v10])]
        ctx=Packing(dims(den),bound(den));check(ctx.eval(den),'zero mixing determinant')
        adj=[(-1,[A,v10]),(1,[A,v00]),(-1,[v11]),(1,[v01])]
        old=fractions(read('eta-mix.txt'),4)
        recorded=json.loads(read('eta-mix.json'))['C'];check(len(recorded)==2 and all(len(row)==2 for row in recorded),'mix JSON shape')
        mix=[]
        for k,(sg,fs) in enumerate(adj):
            m=regenerate([(sg,[qn,vd,*fs])],den,old[k])
            n,d=rat(recorded[k//2][k%2]);equal([(1,[m[0],d])],[(1,[n,m[1]])]);mix.append(m)
        print('PASS four graph mixing fractions',flush=True)
        Y=[fractions(read(f'Y-{h}.txt'),8) for h in range(2)]
        counts=[]
        for slot in range(4):
            old=fractions(read(f'eta/{slot}.txt'),4);out=[]
            for i in range(2):
                for j in range(2):
                    a,b=mix[2*i];c,d=mix[2*i+1];e,f=Y[0][4*j+slot];g,h=Y[1][4*j+slot]
                    expr=[(1,[a,e,d,h]),(1,[c,g,b,f])]
                    denom=[(1,[b,f,d,h])]
                    out.append(regenerate(expr,denom,old[2*i+j]))
            n,d=out[0];p,q=out[3]
            equal([(1,[n,q]),(1,[p,d])],[])
            counts.append({'slot':slot,'numerators':[len(n)for n,d in out],'denominators':[len(d)for n,d in out]})
            print('PASS eta slot',slot,counts[-1],flush=True)
        return {'scope':'independent eta mixing and all 16 eta numerator reconstructions with fixed archive denominator normalization from authenticated Y; not a separate derivation of Y','bundle_sha256':BUNDLE,'upstream_archive_sha256':ARCHIVE,'member_sha256':hashes,'mixing_fractions':4,'eta_fractions':16,'tracefree_slots':4,'slots':counts,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1])),indent=2))
