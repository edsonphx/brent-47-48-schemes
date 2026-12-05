#!/usr/bin/env python3
"""Exact independent reconstruction of all source cofactors and Z quotients.
Requires libgmp. No archived programs or Lean are executed. The source
matrix gauge is checked against the original source/graph data; cofactor
quotients and matrix products are regenerated, not supplied as answers.
Usage: script BUNDLE.zip [cofactors | products M H_START H_STOP]
"""
import hashlib,itertools,json,math,sys,time
from collections import defaultdict
from fractions import Fraction
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from verify_inverse_weights import BUNDLE,ARCHIVE,MEMBER,PREFIX,check,sha,Z,integer,rat,ONE,A,Packing,dims,bound,deg,recover,equal,expression_degrees
ZERO=(0,)*6;O={ZERO:1};AV={(0,0,1,0,0,0):1};TV={(0,0,0,1,0,0):1};G0=(0,0,0,0)
def height(p):return max(map(abs,p.values()),default=0)
def degrees(p):return tuple(max((e[i]for e in p),default=0)for i in range(6))
def edims(expr):return expression_degrees(expr,6,degrees)
def enorm(expr):return bound(expr)
def embed(p):return {(0,0,*e):c for e,c in p.items()}
def addpoly(a,b,sg=1):
    for k,c in b.items():
        a[k]=a.get(k,0)+sg*c
        if not a[k]:del a[k]
class Packed:
    def __init__(self,d,b):
        self.d=tuple(x+1 for x in d);self.s=tuple(math.prod(self.d[:i])for i in range(6));self.count=math.prod(self.d);self.w=max(1,((2*b).bit_length()+7)//8);self.B=1<<(8*self.w);self.cache={}
    def enc(self,p):
        if id(p) in self.cache:return self.cache[id(p)][1]
        n=(1+sum(x*y for x,y in zip(degrees(p),self.s)))*self.w;pos=bytearray(n);neg=bytearray(n)
        for e,c in p.items():
            check(all(x<d for x,d in zip(e,self.d))and abs(c)<self.B//2,'packing bound');i=sum(x*y for x,y in zip(e,self.s))*self.w;(pos if c>=0 else neg)[i:i+self.w]=abs(c).to_bytes(self.w,'little')
        v=Z(bytes(pos))-Z(bytes(neg));self.cache[id(p)]=(p,v);return v
    def eval(self,expr):
        r=Z()
        for sg,fs in expr:
            check(sg in (-1,1),'invalid expression sign')
            if any(not p for p in fs):continue
            v=self.enc(fs[0]) if fs else self.enc(O)
            for p in fs[1:]:v=v*self.enc(p)
            r=r+v if sg==1 else r-v
        return r
    def decode(self,v,cap):
        raw=v.bytes();check(len(raw)<=self.count*self.w,'packed overflow');carry=0;out={};sg=-1 if v.v.size<0 else 1
        for i in range(min(self.count,(len(raw)+self.w-1)//self.w+1)):
            x=int.from_bytes(raw[i*self.w:(i+1)*self.w],'little')+carry
            if x>=self.B//2:x-=self.B;carry=1
            else:carry=0
            if x:
                e=tuple(i//s%d for s,d in zip(self.s,self.d));check(all(a<=b for a,b in zip(e,cap)),'degree bound');out[e]=sg*x
        check(not carry,'carry overflow');return out

def expand(expr):
    d=edims(expr);ctx=Packed(d,enorm(expr));v=ctx.eval(expr);out=ctx.decode(v,d);check(not(v-ctx.enc(out)),'expansion residual');return out

def quotient(expr,d,old):
    cap=degrees(old);h=height(old);qnorm=math.prod(x+1 for x in cap)*h;dd=degrees(d);nd=edims(expr);ctx=Packed(tuple(max(n,x+y)for n,x,y in zip(nd,dd,cap)),enorm(expr)+sum(map(abs,d.values()))*qnorm);v=ctx.eval(expr);ed=ctx.enc(d);q=ctx.decode(v.quotient(ed),cap);check(all(abs(c)<=h for c in q.values()),'quotient height');check(not(v-ed*ctx.enc(q)),'exact quotient residual');check(q==old,'archive quotient mismatch');return q

def parse(raw):
    lines=raw.splitlines();i=0;out=[]
    while i<len(lines):
        n=int(lines[i]);check(n>=0 and i+1+n<=len(lines),'term count');p={}
        for line in lines[i+1:i+1+n]:
            v=tuple(map(int,line.split()));check(len(v)==8 and all(x>=0 for x in v[:7])and v[7]!=0 and v[:7]not in p,'malformed term');p[v[:7]]=v[7]
        out.append(p);i+=1+n
    return out

def slice_m(p,m):return {e[:6]:c for e,c in p.items()if e[6]==m}
def no_m(p):
    check(all(e[6]==0 for e in p),'unexpected m degree');return slice_m(p,0)
def split_sr(p):
    r=defaultdict(dict)
    for e,c in p.items():r[e[:2]][e[2:]]=c
    return dict(r)
def source_poly(raw):
    p={}
    for e,c in raw:
        check(len(e)==4 and all(type(x)is int and x>=0 for x in e),'source exponent');k=(e[2],e[3],e[0],e[1],0,0);check(k not in p,'duplicate source');p[k]=Fraction(c)
    return p
def scale_integral(p):
    d=math.lcm(*(c.denominator for c in p.values()));return {e:int(c*d)for e,c in p.items()},d

def verify_source(B,cn,cd,D,graph,source,normdata,square):
    check(source['variables']==['A','T','s','r'],'source order');gh=[A,{(0,1,0,0):1},{G0:1,(1,0,0,0):1},{(1,0,0,0):1,(0,2,0,0):1}]
    SD=source_poly(source['den']);sd,ss=scale_integral(SD);ebase={(1,0,0,0,0,0):1,(0,1,0,0,0,0):1,(2,1,0,0,0,0):1,(1,2,0,0,0,0):1};check(expand([(1,[ebase,*map(embed,gh)])])==sd and ss==1,'source denominator')
    cols=list(map(rat,normdata['column_scales']));es=[list(map(rat,row))for row in graph['E']];odd=[integer(p)for p in normdata['odd_scales']]
    for h in range(4):
        for i,j in itertools.product(range(4),repeat=2):
            H=source_poly(source['polynomial_T0'][h][8*i+j+4*(h//2)]);H={k:-v if h>=2 and j>=2 else v for k,v in H.items()};hn,hd=scale_integral(H);cnj,cdj=cols[j];en,ed=es[h][i];extra=[] if h<2 else [embed(odd[h-2])];ed6=embed(ed);hd6={ZERO:hd}
            rhs=[(1,[hn,ed6,embed(cnj),*extra])]
            if i==j:rhs.append((-1,[sd,hd6,embed(en),embed(cnj),*extra]))
            lhs=[(1,[B[h][i][j],hd6,ed6,embed(cdj)])]
            check(not expand(lhs+[(-s,fs)for s,fs in rhs]),f'original source gauge {h},{i},{j}')
    n,d=map(embed,rat(graph['cg']));check(not expand([(1,[cn,d]),(-1,[cd,n])]),'cg normalization')
    sq={}
    for (s,r),p in zip(square['mons'],square['coeffs'],strict=True):
        for e,c in p:
            check(len(e)in (4,5)and all(x==0 for x in e[4:]),'square exponent');k=(s,r,*e[:4]);check(k not in sq,'duplicate D term');sq[k]=Fraction(c)*Fraction(normdata['D_scale'])
    check(sq==D,'square-root normalization');print('PASS original 64 source matrix entries, c_g and D',flush=True)

def divide_e(p):
    # Divide by s+r and then by sr+1 over Z[A,T,z,w], using monic
    # leading donor terms and exact subtraction of graph dictionaries.
    groups=split_sr(p)
    for lead,other in [((1,0),(0,1)),((1,1),(0,0))]:
        q={}
        while groups:
            k=max(groups);a=groups.pop(k);check(k[0]>=lead[0]and k[1]>=lead[1],'nonexact e division');d=(k[0]-lead[0],k[1]-lead[1]);check(d not in q,'quotient slot');q[d]=a;tail=(d[0]+other[0],d[1]+other[1]);b=groups.setdefault(tail,{});addpoly(b,a,-1)
            if not b:groups.pop(tail)
        groups=q
    return {(*k,*e):c for k,p in groups.items()for e,c in p.items()}

def verify(bundle,mode='cofactors',m=0,hstart=0,hstop=4):
    with bundle.open('rb')as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle)as z:
        check(z.namelist().count(MEMBER)==1,'missing or duplicate archive member')
        raw=z.read(MEMBER)
    check(sha(raw)==ARCHIVE,'archive hash')
    with ZipFile(BytesIO(raw))as z:
        hashes={}
        def read(n):
            path=PREFIX+n
            check(z.namelist().count(path)==1,'missing or duplicate '+n)
            b=z.read(path);hashes[n]=sha(b);return b
        def get(n):return json.loads(read(n))
        p=parse(read('upstream/adj_input.txt'));o=parse(read('upstream/odd_input.txt'));j=parse(read('upstream/adj_quotient.txt'));check(len(p)==19 and len(o)==32 and len(j)==32,'source shape');check(all(e[6]<=1 for a in p[:16]for e in a),'pencil degree')
        B=[[[slice_m(p[4*i+j],h)if h<2 else no_m(o[16*(h-2)+4*i+j])for j in range(4)]for i in range(4)]for h in range(4)];cn,cd,D=map(no_m,p[16:]);J=[[[no_m(j[2*(4*i+k)+m])for k in range(4)]for i in range(4)]for m in range(2)];results=[]
        if mode=='cofactors':
            verify_source(B,cn,cd,D,get('upstream/inputs/graph193.json'),get('upstream/inputs/source160.json'),get('upstream/normalization.json'),get('upstream/inputs/square193.json'))
            for i,k in itertools.product(range(4),repeat=2):
                rows=[x for x in range(4)if x!=k];cols=[x for x in range(4)if x!=i];v=[[]for _ in range(4)]
                for perm in itertools.permutations(range(3)):
                    sg=(-1)**(i+k+sum(perm[a]>perm[b]for a in range(3)for b in range(a+1,3)))
                    for choices in itertools.product(range(2),repeat=3):v[sum(choices)].append((sg,[B[choices[a]][rows[a]][cols[perm[a]]]for a in range(3)]))
                v=list(map(expand,v));e0=[(1,[cd,cd,v[0]]),(1,[AV,cd,cd,v[2]]),(-1,[AV,cn,cd,v[3]])];e1=[(1,[cd,cd,v[1]]),(-1,[cn,cd,v[2]]),(1,[AV,cd,cd,v[3]]),(1,[cn,cn,v[3]])]
                q0=quotient(e0,D,J[0][i][k]);q1=quotient(e1,D,J[1][i][k]);results.append({'row':i,'column':k,'terms':[len(q0),len(q1)]});print('PASS cofactor',i,k,len(q0),len(q1),flush=True)
        elif mode=='products':
            check(m in (0,1)and 0<=hstart<hstop<=4,'product range');C=[[divide_e(expand([(1,[B[1][i][k],J[m][k][j]])for k in range(4)]))for j in range(4)]for i in range(4)];print('PASS first products',m, sum(len(x)for row in C for x in row),flush=True)
            allowed={(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(4,1),(4,2)};diag={(1,2),(2,1),(2,3),(3,2)}
            for h in range(hstart,hstop):
                for i,j in itertools.product(range(4),repeat=2):
                    ix=64*m+16*h+4*i+j;old=parse(read(f'Z/{ix}.txt'));check(len(old)==1,'Z shape');q=divide_e(expand([(1,[C[i][k],B[h][k][j]])for k in range(4)]));check(q==no_m(old[0]),f'Z coefficient mismatch {ix}');check(all(e[:2]in allowed for e in q),'Z donor support');check(h>=2 or i!=j or all((e[0]+e[1])%2==0 or e[:2]in diag for e in q),'Z diagonal odd support');results.append({'index':ix,'monomials':len(q)});print('PASS Z',ix,len(q),flush=True)
        else:raise ValueError('unknown mode')
        return {'scope':'original source gauge and cofactor regeneration' if mode=='cofactors' else 'fresh exact matrix product quotient regeneration from regenerated cofactor inputs','mode':mode,'range':[m,hstart,hstop]if mode=='products'else None,'bundle_sha256':BUNDLE,'upstream_archive_sha256':ARCHIVE,'member_sha256':hashes,'entries':results,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if not 2<=len(sys.argv)<=6:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1]),*(sys.argv[2:3]+list(map(int,sys.argv[3:])))),indent=2))
