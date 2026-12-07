#!/usr/bin/env python3
"""Fresh W numerator regeneration, using authenticated Z quotients.
The recorded canceled graph factor multiplicities specify the output
normalization. No archived executable or Lean invocation. Each donor
monomial is reconstructed separately over Z[A,T,z,w].
Usage: script PUBLICATION_BUNDLE.zip [start [stop]]
"""
import hashlib,json,math,sys,time
from collections import defaultdict
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from verify_inverse_weights import BUNDLE,ARCHIVE,MEMBER,PREFIX,check,sha,integer,ONE,Packing,dims,bound,deg,norm,Z

def grouped(raw):
    lines=raw.splitlines();check(lines and int(lines[0])==len(lines)-1,'term count');groups=defaultdict(dict)
    for line in lines[1:]:
        v=tuple(map(int,line.split()));check(len(v)==8 and all(x>=0 for x in v[:7]) and v[6]==0 and v[7]!=0,'bad term');sr=v[:2];e=v[2:6];p=groups[sr];check(e not in p,'duplicate monomial');p[e]=v[7]
    return dict(groups)

def recover_group(ctx,num,encoded_den,cap,height):
    # The coefficient bound was established for every group before packing.
    # A second residual check verifies that decoded coefficients multiply
    # back exactly; bounded signed radix is injective on the residual.
    encoded=ctx.eval(num);q=ctx.decode(encoded.quotient(encoded_den),cap);check(all(abs(v)<=height for v in q.values()),'height bound');check(not (encoded-encoded_den*ctx.enc(q)),'quotient residual');return q

def verify(bundle,start=0,stop=64):
    check(0<=start<stop<=64,'entry range')
    with bundle.open('rb') as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle) as z:
        check(z.namelist().count(MEMBER)==1,'missing or duplicate archive member')
        raw=z.read(MEMBER)
    check(sha(raw)==ARCHIVE,'archive hash')
    with ZipFile(BytesIO(raw)) as z:
        hashes={}
        def read(n):
            path=PREFIX+n
            check(z.namelist().count(path)==1,'missing or duplicate '+n)
            b=z.read(path);hashes[n]=sha(b);return b
        scaled=json.loads(read('scaled-weights.json'));df=json.loads(read('den-factors.json'));a,b=map(integer,scaled['numerators']);chi=integer(scaled['chi']);factors=[(integer(p),n) for p,n in df['factors']];unit={(0,0,0,0):int(df['unit'])};sn,sd=map(integer,scaled['factor']);check(sn==ONE,'factor numerator')
        factor_expression=[(1,[unit]+[p for p,n in factors for _ in range(n)])];expr=factor_expression+[(-1,[sd])];check(not Packing(dims(expr),bound(expr)).eval(expr),'full denominator factorization')
        results=[]
        for i in range(start,stop):
            t=time.monotonic();z0=grouped(read(f'Z/{i}.txt'));z1=grouped(read(f'Z/{i+64}.txt'));old=grouped(read(f'Wr/{i}.txt'));cancel=list(map(int,read(f'Wr/{i}.log').split()));check(len(cancel)==len(factors) and all(0<=c<=n for c,(_,n) in zip(cancel,factors)),'cancellation vector');den=[(1,[p for (p,n),c in zip(factors,cancel) for _ in range(c)])];den[0][1].append(ONE)
            extra=[chi] if i<32 else [];slots=sorted(set(z0)|set(z1)|set(old));jobs=[];dd=dims(den);den_bound=bound(den);shape=list(dd);maxbound=1
            for sr in slots:
                p=old.get(sr,{});cap=deg(p);height=max(map(abs,p.values()),default=0);num=[(-1,[a,z0.get(sr,{})]+extra),(-1,[b,z1.get(sr,{})]+extra)];nd=dims(num);shape=[max(s,x,y+c) for s,x,y,c in zip(shape,nd,dd,cap,strict=True)];maxbound=max(maxbound,bound(num)+den_bound*math.prod(c+1 for c in cap)*height);jobs.append((sr,p,num,cap,height))
            # Cache only shared graph factors, not the full per-slot input
            # polynomials. Reusing the exact denominator avoids repeated work.
            ctx=Packing(tuple(shape),maxbound);ed=ctx.eval(den);check(ed,'zero cancellation factor');base_cache=dict(ctx.cache);base_cache.update({id(p):(p,ctx.enc(p)) for p in [a,b,chi,ONE]});count=0
            for sr,p,num,cap,height in jobs:
                q=recover_group(ctx,num,ed,cap,height);check(q==p,f'entry {i}, donor slot {sr}');count+=len(q);ctx.cache=dict(base_cache)
            results.append({'entry':i,'donor_slots':len(slots),'monomials':count,'cancellations':cancel});print(f'PASS W {i}: {len(slots)} slots, {count} monomials, {time.monotonic()-t:.2f}s',flush=True)
        return {'scope':'regenerated W numerators from authenticated Z quotients, previously independently regenerated primitive weights, and recorded graph cancellation factors; not regeneration of Z itself','bundle_sha256':BUNDLE,'upstream_archive_sha256':ARCHIVE,'range':[start,stop],'member_sha256':hashes,'entries':results,'total_monomials':sum(r['monomials'] for r in results),'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if not 2<=len(sys.argv)<=4:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1]),*map(int,sys.argv[2:])),indent=2))
