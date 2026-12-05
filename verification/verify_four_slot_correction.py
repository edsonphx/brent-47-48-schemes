#!/usr/bin/env python3
"""Reconstruct all selected first-order corrections and four-slot eta matrices.
The compressed graph normalization is checked against the actual source;
forcing coefficients and Y/eta numerators are regenerated, not replayed.
Requires SymPy and libgmp. No Lean or archived executable is invoked.
Usage: script BUNDLE.zip [row (0 or 1)]
"""
import hashlib,itertools,json,math,sys,time
from fractions import Fraction
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from sympy import QQ
from sympy.polys.rings import ring
from verify_inverse_weights import BUNDLE,ARCHIVE,MEMBER,PREFIX,check,sha,integer,rat,ONE,A,Packing,dims,bound,deg,recover,equal
from verify_resolvent_numerators import grouped
from verify_trace_selector import parse_polys,graph_only,add_poly
T={(0,1,0,0):1};ZERO=(0,)*4;SLOTS=[(0,1),(1,0),(1,2),(2,1)]
def expand(expr):
    d=dims(expr);ctx=Packing(d,bound(expr));v=ctx.eval(expr);p=ctx.decode(v,d);check(not(v-ctx.enc(p)),'expanded residual');return p
def regen(expr,den,old):
    q=recover(expr,den,deg(old),max(map(abs,old.values()),default=0));check(q==old,'rational coefficient mismatch');return q
def scale(p,c):return {e:x*c for e,x in p.items()if x*c}
def prod_group(a,b):
    out={}
    for (s,r),p in a.items():
        for (t,u),q in b.items():out.setdefault((s+t,r+u),[]).append((1,[p,q]))
    return out
def denom_poly(factors):return expand([(1,factors+[ONE])])
def fraction_from_field(f):
    return rat([[[list(e),str(c)]for e,c in f.numer.items()],[[list(e),str(c)]for e,c in f.denom.items()]])
def match_field(f,fn,fd,extra):
    n,d=fraction_from_field(f);equal([(1,[n,fd])],[(1,[d,fn,*extra])])
def read_graph_frac(p):
    ps=list(parse_polys(p));check(len(ps)%2==0,'fraction record');return [(graph_only(ps[i]),graph_only(ps[i+1]))for i in range(0,len(ps),2)]
def divide_shift(groups,shift):
    out={}
    for (s,r),p in groups.items():
        check(s>=shift[0]and r>=shift[1],'nondivisible monomial');out[s-shift[0],r-shift[1]]=p
    return out
def divide_linear(groups,lead,tail,tail_sign):
    groups=dict(groups);out={}
    while groups:
        s,r=max(groups);p=groups.pop((s,r));check(s>=lead[0]and r>=lead[1],'nonexact donor division');k=(s-lead[0],r-lead[1]);check(k not in out,'repeated quotient');out[k]=p;u=(k[0]+tail[0],k[1]+tail[1]);x=add_poly(groups.get(u,{}),scale(p,-tail_sign));
        if x:groups[u]=x
        else:groups.pop(u,None)
    return out

def verify(bundle,h):
    check(h in (0,1),'row')
    with bundle.open('rb')as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle)as z:raw=z.read(MEMBER)
    check(sha(raw)==ARCHIVE,'archive hash')
    with ZipFile(BytesIO(raw))as z:
        hashes={}
        def read(n):b=z.read(PREFIX+n);hashes[n]=sha(b);return b
        def get(n):return json.loads(read(n))
        G=get('upstream/inputs/graph193.json');N=get('upstream/normalization.json');SRC=get('upstream/inputs/source160.json');tc=get('trace-constants.json');check(SRC['variables']==['A','T','s','r'],'source order');wd=integer(tc['W_den']);ell=list(parse_polys(read('ell.txt')));check(len(ell)==2,'ell shape');L,ld=ell[0],graph_only(ell[1]);adj=read('upstream/adj_input.txt').splitlines();i=0
        for k in range(18):n=int(adj[i]);check(n>=0 and i+1+n<=len(adj),'adj input');i+=1+n
        D=grouped(b'\n'.join(adj[i:]));check(sum(map(len,D.values()))==332,'D shape');raw=read('Wnorm.txt').splitlines();i=0;wn={}
        while i<len(raw):
            ix=int(raw[i]);n=int(raw[i+1]);check(ix not in wn,'duplicate Wnorm');wn[ix]=graph_only(grouped(b'\n'.join(raw[i+1:i+2+n])));i+=n+2
        R,a0,t0,z0,w0=ring('A,T,z,w',QQ);F=R.to_field();a,t,zz,ww=F.gens
        def pp(p):return R.from_dict({tuple(e):QQ(c)for e,c in p})
        def rf(p):n,d=map(pp,p);check(d,'zero graph denominator');return F(n)/F(d)
        col=list(map(rf,N['column_scales']));chi=F(pp(N['odd_scales'][0]));kg=(a+1)*(a+t*t)**2/8
        Ve,Vo=[[[rf([p,G[k][1]])for p in row]for row in G[k][0]]for k in ('Ve','Vo')];E=[[rf(x)for x in row]for row in G['E']];q0=rf(G['q0']);ap=[E[0][j]/E[1][j]for j in range(4)];bp=[[E[i+2][j]/E[1][j]for j in range(4)]for i in range(2)];forcings={};counts=[];graph_checks=0
        for j in (1,2):
            tstart=time.monotonic();c=get(f'compressed-{h}-{j}.json');check(c['h']==h and c['j']==j,'selected row');fn,fd=map(integer,c['factor']);gw,gb,gl=map(integer,c['groups']);check(fd,'zero forcing denominator');kp=[bp[h][j]*(Ve[0][i]-ap[0]*Ve[1][i])/(ap[0]-ap[j])for i in range(2)];km=[-bp[h][0]*(Ve[0][i]-ap[j]*Ve[1][i])/(ap[0]-ap[j])for i in range(2)];vv=Vo[h];sc=1/a if j==2 else F(QQ(1,2));weights=[(16*i+j,g,sc*ks[i]/(chi*col[j]*kg))for i in range(2)for g,ks in [(0,kp),(1,km)]]+[(16*(i+2)+j,0,sc*vv[i]/(chi*col[j]*kg))for i in range(2)]
            W=[]
            for (ix,g,p),(ii,gg,q) in zip(c['W'],weights):
                check((ix,g)==(ii,gg),'W coefficient order');wt=integer(p);match_field(q,fn,fd,[gw,wt,wd]);graph_checks+=1;raw=grouped(read(f'Wr/{ix}.txt'));W.append(({k:scale(p,-1 if g and sum(k)%2 else 1)for k,p in raw.items()},[wn[ix],wt,gw]))
            def source(i):
                out={}
                for e,v in SRC['polynomial_T0'][i][j+4*(i//2)]:
                    k=tuple(e[2:]);out[k]=out.get(k,F.zero)+QQ(v)*a**e[0]*t**e[1]*(-1 if i>=2 and j>=2 else 1)/kg
                return {k:v for k,v in out.items()if v}
            src=list(map(source,range(4)));slots=set().union(*(set(p)for p in src));B={};LP={}
            for k in slots:
                p=[s.get(k,F.zero)for s in src];minus=[(-1 if sum(k)%2==0 else 1)*x for x in p];B[k]=(p[1]*kp[1]+minus[1]*km[1])*sc/a;LP[k]=-sum((p[i]*kp[i]+minus[i]*km[i]+p[i+2]*vv[i]/q0 for i in range(2)),F.zero)*sc
            B={k:v for k,v in B.items()if v};LP={k:v for k,v in LP.items()if v};bb={tuple(k):integer(v)for k,v in c['B']};ll={tuple(k):integer(v)for k,v in c['L']};check(set(B)==set(bb)and set(LP)==set(ll),'source coefficient slots')
            for k,v in B.items():match_field(v,fn,fd,[gb,bb[k]]);graph_checks+=1
            for k,v in LP.items():match_field(v,fn,fd,[gl,ll[k],ld]);graph_checks+=1
            print('PASS original selected graph weights',h,j,'seconds',round(time.monotonic()-tstart,2),flush=True)
            exprs={}
            for w,fs in W:
                for k,p in w.items():exprs.setdefault(k,[]).append((1,[p,*fs,fn]))
            for x,y,g in [(D,bb,gb),(L,ll,gl)]:
                for k,expr in prod_group(x,y).items():exprs.setdefault(k,[]).extend((s,[*fs,g,fn])for s,fs in expr)
            out={}
            for k,expr in sorted(exprs.items()):
                p=expand(expr)
                if p:out[k]=p
            allowed={(s+x,r+y)for s,r in SLOTS for x,y in ([(1,1),(0,1)]if j==2 else [(1,2),(1,1),(0,2),(0,1)])};check(set(out)<=allowed,'selected forcing support')
            names=[n for n in z.namelist()if n.startswith(PREFIX+f'coeffs/{h}-{j}-')];check(names,'archived coefficient coverage')
            for n in names:
                name=n[len(PREFIX):];sr=tuple(map(int,name.rsplit('/',1)[1][:-4].split('-')[-2:]));p=graph_only(grouped(read(name)));check(p==out.get(sr,{}),'stored selected coefficient mismatch')
            forcings[j]=(out,fd);counts.append({'column':j,'donor_slots':len(out),'monomials':sum(map(len,out.values())),'archive_coefficient_files':len(names)});print('PASS regenerated complete forcing',h,j,counts[-1],flush=True)
        F1,d1=forcings[1];F2,d2=forcings[2];y0=divide_linear(divide_shift(F2,(0,1)),(1,0),(0,0),-1);check(set(y0)<=set(SLOTS),'Y0 support');old=read_graph_frac(read(f'Y-{h}.txt'));check(len(old)==8,'Y shape');new=[]
        for k,(n,d) in zip(SLOTS,old[:4]):new.append((regen([(1,[y0.get(k,{}),d])],[(1,[d2])],n),d))
        pair=[graph_only(x)for x in parse_polys(read(f'pair-{h}.txt'))];check(len(pair)==2,'pair shape');p1,p2=pair;equal([(1,[d1,p1])],[(1,[d2,p2])]);common=denom_poly([d1,p1]);gexpr={}
        for k,p in F1.items():gexpr.setdefault(k,[]).append((1,[p,p1]))
        for (s,r),p in F2.items():gexpr.setdefault((s,r),[]).append((1,[A,T,p,p2]));gexpr.setdefault((s,r+1),[]).append((-1,[A,p,p2]))
        GP={k:expand(expr)for k,expr in gexpr.items()};GP={k:p for k,p in GP.items()if p};yn={k:expand([(sg,[p,fac])])for k,sg,p,fac in [(SLOTS[0],1,GP.get((0,2),{}),T),(SLOTS[1],1,GP.get((1,1),{}),T),(SLOTS[2],1,GP.get((1,4),{}),T),(SLOTS[3],-1,GP.get((3,3),{}),A)]};yd=denom_poly([common,A,T]);proof={}
        for (s,r),p in yn.items():
            for a1,b1,sg,c in [(1,2,1,T),(1,1,1,T),(0,2,-1,A),(0,1,-1,A)]:proof.setdefault((s+a1,r+b1),[]).append((sg,[p,c]))
        for k in set(proof)|set(GP):equal(proof.get(k,[]),[(-1,[A,T,GP.get(k,{})])])
        for k,(n,d) in zip(SLOTS,old[4:]):new.append((regen([(1,[yn[k],d])],[(1,[yd])],n),d))
        print('PASS all eight Y coefficients and exact triangular equations for row',h,flush=True)
        return {'scope':'independent selected correction regeneration: original graph/source weights, full forcing polynomials and all eight Y rational numerators; eta multiplication separate','row':h,'bundle_sha256':BUNDLE,'upstream_archive_sha256':ARCHIVE,'member_sha256':hashes,'graph_coefficient_checks':graph_checks,'forcing':counts,'Y_numerator_monomials':[len(n)for n,d in new],'exact_triangular_equations':2,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if len(sys.argv)!=3:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1]),int(sys.argv[2])),indent=2))
