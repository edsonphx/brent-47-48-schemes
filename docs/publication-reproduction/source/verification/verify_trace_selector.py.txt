#!/usr/bin/env python3
"""Regenerate trace selector and graph weights with exact coefficient arithmetic.
Requires libgmp; no Lean or archived executable. The authenticated Z and D
inputs, archived output denominators, and independently regenerated W
numerators are the explicit dependencies of this reconstruction.
Usage: script PUBLICATION_BUNDLE.zip
"""
import hashlib,json,math,sys
from collections import defaultdict
from fractions import Fraction
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from verify_inverse_weights import BUNDLE,ARCHIVE,MEMBER,PREFIX,check,sha,integer,rat,ONE,A,Packing,dims,bound,deg,recover,equal
from verify_resolvent_numerators import grouped
ZERO=(0,0,0,0); T={(0,1,0,0):1}; TWO={ZERO:2}; GH=[A,T,{ZERO:1,(1,0,0,0):1},{(1,0,0,0):1,(0,2,0,0):1}]
def height(p):return max(map(abs,p.values()),default=0)
def regen(num,den,old):
    q=recover(num,den,deg(old),height(old));check(q==old,'coefficient mismatch');return q
def parse_polys(raw):
    lines=raw.splitlines();i=0
    while i<len(lines):
        n=int(lines[i]);check(n>=0 and i+1+n<=len(lines),'polynomial count');yield grouped(b'\n'.join(lines[i:i+1+n]));i+=1+n

def graph_only(p):
    check(set(p)<= {(0,0)},'unexpected donor monomial');return p.get((0,0),{})
def make_poly(expr,old):return regen(expr,[(1,[ONE])],old)
def add_poly(a,b):
    r=dict(a)
    for k,v in b.items():
        r[k]=r.get(k,0)+v
        if not r[k]:del r[k]
    return r

def verify(bundle):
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
        def get(n):return json.loads(read(n))
        G=get('upstream/inputs/graph193.json');N=get('upstream/normalization.json');SRC=get('upstream/inputs/source160.json');trace=get('trace-constants.json');df=get('den-factors.json');check(SRC['variables']==['A','T','s','r'],'source variables')
        vraw=G['Ve'][0][1]+[G['Ve'][1]];vscale=math.lcm(*(Fraction(c).denominator for p in vraw for _,c in p));ve0,ve1,ved=[integer([[e,str(Fraction(c)*vscale)] for e,c in p]) for p in vraw];ves=[ve0,ve1]
        E=list(map(rat,G['E'][1]));cols=list(map(rat,N['column_scales']));chi=integer(N['odd_scales'][0]);check(chi==integer(N['odd_scales'][1]),'chi')
        coeffs=[]
        for h in range(2):
            row=[]
            for j in range(4):
                terms=SRC['polynomial_T0'][h][9*j];p={}
                for e,c in terms:
                    check(len(e)==4,'source exponent')
                    if e[2:]==[1,1]:
                        k=(e[0],e[1],0,0);check(k not in p,'duplicate source coefficient');p[k]=Fraction(c)
                row.append(p)
            coeffs.append(row)
        sc=math.lcm(*(c.denominator for row in coeffs for p in row for c in p.values()));coeffs=[[{e:int(c*sc) for e,c in p.items()}for p in row]for row in coeffs];scalar={ZERO:sc}
        # Common denominator for the eight original diagonal summands.
        delta_den=[scalar,ved,*GH,*[n for n,d in E]];delta_num=[];gamma_num=[]
        for h in range(2):
            for j in range(4):
                fs=[TWO,ves[h],coeffs[h][j],E[j][1],*[E[k][0] for k in range(4) if k!=j]]
                if coeffs[h][j]:
                    delta_num.append((1,fs))
                    if h==1:gamma_num.append((1,fs))
        old,dd=map(integer,trace['delta']);dn=regen([(s,fs+[dd])for s,fs in delta_num],[(1,delta_den)],old);check(dn,'zero delta');print('PASS regenerated delta',len(dn),flush=True)
        old,gd=map(integer,trace['gamma']);gn=regen([(s,fs+[dd,gd])for s,fs in gamma_num],[(1,delta_den+[A,dn])],old);print('PASS regenerated gamma',len(gn),flush=True)
        td=integer(trace['trace_den']);oldweights=list(map(integer,trace['trace_weights']));check(len(oldweights)==9,'trace weight inventory');weights=[]
        for h in range(2):
            for j in range(4):
                cn,cd=cols[j];en,ed=E[j];num=[(1,[ves[h],cd,ed,dd,td])];den=[(1,[ved,chi,*GH,cn,en,dn])];weights.append(regen(num,den,oldweights[4*h+j]));print('PASS trace weight',4*h+j,len(weights[-1]),flush=True)
        weights.append(regen([(1,[gn,td])],[(1,[gd])],oldweights[8]));print('PASS trace weight 8',len(weights[-1]),flush=True)
        factors=[(integer(p),n)for p,n in df['factors']];unit={ZERO:int(df['unit'])};inds=[0,5,10,15,16,21,26,31,1,2,17,18,33,34,49,50];check(inds==trace['selected_indices'],'selected indices')
        cancels={i:list(map(int,read(f'Wr/{i}.log').split()))for i in inds};check(all(len(v)==len(factors) and all(0<=x<=n for x,(_,n)in zip(v,factors))for v in cancels.values()),'cancellation counts');minimum=[min(v[k]for v in cancels.values())for k in range(len(factors))];check(minimum==trace['minimum_factors'],'minimum factors')
        wd=make_poly([(1,[unit,*[p for (p,n),m in zip(factors,minimum)for _ in range(n-m)]])],integer(trace['W_den']));print('PASS common W denominator',len(wd),flush=True)
        # Confirm the exact original graph text and all renormalization multipliers.
        text=read('trace-input.txt').splitlines();check(int(text[-1])==len(inds),'trace input count');actual=[graph_only(p)for p in parse_polys(b'\n'.join(text[:-1]))];check(actual==[wd,td,*weights],'trace-input mismatch')
        raw=read('Wnorm.txt').splitlines();i=0;norms={}
        while i<len(raw):
            check(i+1<len(raw),'truncated Wnorm header');k=int(raw[i]);n=int(raw[i+1]);check(n>=0 and k not in norms and k in inds and i+2+n<=len(raw),'Wnorm record');old=graph_only(grouped(b'\n'.join(raw[i+1:i+2+n])));norms[k]=make_poly([(1,[ONE,*[p for (p,_),x,m in zip(factors,cancels[k],minimum)for _ in range(x-m)]])],old);i+=2+n
        check(set(norms)==set(inds),'Wnorm coverage');print('PASS all W renormalization factors',flush=True)
        # D is the original zero-m-degree coefficient of the physical source
        # adjugate input (the previous 18 polynomials are not discarded by a
        # parser: their boundaries and shape are checked explicitly here).
        adj=read('upstream/adj_input.txt').splitlines();i=0
        for k in range(18):
            n=int(adj[i]);check(n>=0 and i+1+n<=len(adj),'adj input count');i+=1+n
        D=grouped(b'\n'.join(adj[i:]));check(sum(map(len,D.values()))==332,'D shape')
        parts=[];part_counts=[]
        for h in range(9):
            old=grouped(read(f'trace-parts/{h}.txt'));src={}
            if h<8:
                ix=16*(h//4)+5*(h%4);w=grouped(read(f'Wr/{ix}.txt'))
                for (s,r),p in w.items():
                    if (s+r)%2:
                        check(s>=1 and r>=1,'nondivisible odd part');src[s-1,r-1]={e:2*c for e,c in p.items()}
                extra=[norms[ix],weights[h]]
            else:src=D;extra=[wd,weights[8]]
            new={}
            for slot in sorted(set(old)|set(src)):
                q=make_poly([(1,[src.get(slot,{}),*extra])],old.get(slot,{}))
                if q:new[slot]=q
            check(new==old,'trace part mismatch');parts.append(new);part_counts.append(sum(map(len,new.values())));print('PASS trace part',h,part_counts[-1],flush=True)
        total={}
        for part in parts:
            for k,p in part.items():total[k]=add_poly(total.get(k,{}),p)
        total={k:p for k,p in total.items()if p};check(set(total)<= {(1,0),(0,1),(1,2),(2,1)},'trace support')
        ell=list(parse_polys(read('ell.txt')));check(len(ell)==2,'ell shape');old,ed=ell[0],graph_only(ell[1]);new={}
        for slot in sorted(set(total)|set(old)):
            p=regen([(1,[total.get(slot,{}),ed])],[(1,[wd,td])],old.get(slot,{}))
            if p:new[slot]=p
        check(new==old,'ell mismatch');print('PASS exact trace selector',sum(map(len,new.values())),len(ed),flush=True)
        return {'scope':'fresh regeneration of trace graph weights, normalization factors, all nine trace parts and final four-slot trace selector; inputs are authenticated original D and W numerators independently regenerated from Z','bundle_sha256':BUNDLE,'upstream_archive_sha256':ARCHIVE,'member_sha256':hashes,'delta_monomials':len(dn),'gamma_monomials':len(gn),'trace_weight_monomials':[len(p)for p in weights],'trace_weight_count':len(weights),'normalization_count':len(norms),'trace_part_monomials':part_counts,'trace_selector_monomials':sum(map(len,new.values())),'trace_selector_denominator_monomials':len(ed),'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1])),indent=2))
