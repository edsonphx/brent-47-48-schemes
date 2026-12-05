#!/usr/bin/env python3
"""Exact inverse-weight reconstruction (requires libgmp and Python 3.11+).
Archive denominators specify normalization; archived numerators are not
reconstruction inputs. Degree and height bounds only select a radix.
No archived code or Lean is executed. Usage: script PUBLICATION_BUNDLE.zip.
"""
import ctypes as C
import ctypes.util
import hashlib, json, math, sys
from fractions import Fraction
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
BUNDLE='ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992'
ARCHIVE='997af26e1dcb009b7d0c6d579b729057b4910285756127b640456f4e5586096d'
MEMBER='characteristic-zero/archives/agent_5_cycle_195_four_slot_correction.zip'
PREFIX='agent5_cycle195_delivery/'
def check(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
class MPZ(C.Structure):
    _fields_=[('alloc',C.c_int),('size',C.c_int),('limbs',C.c_void_p)]
lib=C.CDLL(ctypes.util.find_library('gmp')); ptr=C.POINTER(MPZ)
def bind(n,args,ret=None):
    f=getattr(lib,'__gmpz_'+n);f.argtypes=args;f.restype=ret;return f
init=bind('init',[ptr]);clear=bind('clear',[ptr]);imp=bind('import',[ptr,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]);export=bind('export',[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,ptr],C.c_void_p)
size=bind('sizeinbase',[ptr,C.c_int],C.c_size_t);add=bind('add',[ptr]*3);sub=bind('sub',[ptr]*3);mul=bind('mul',[ptr]*3);qr=bind('tdiv_qr',[ptr]*4)
class Z:
    def __init__(self,b=b''):
        self.v=MPZ();init(C.byref(self.v))
        if b:imp(C.byref(self.v),len(b),-1,1,0,0,b)
    def __del__(self):clear(C.byref(self.v))
    def op(self,b,f):
        r=Z();f(C.byref(r.v),C.byref(self.v),C.byref(b.v));return r
    def __add__(self,b):return self.op(b,add)
    def __sub__(self,b):return self.op(b,sub)
    def __mul__(self,b):return self.op(b,mul)
    def __bool__(self):return self.v.size!=0
    def quotient(self,d):
        check(d,'zero divisor');q,r=Z(),Z();qr(C.byref(q.v),C.byref(r.v),C.byref(self.v),C.byref(d.v));check(not r,'nonexact division');return q
    def bytes(self):
        b=C.create_string_buffer((size(C.byref(self.v),2)+7)//8);n=C.c_size_t();export(b,C.byref(n),-1,1,0,0,C.byref(self.v));return b.raw[:n.value]
ONE={(0,0,0,0):1};A={(1,0,0,0):1}
def poly(raw):
    p={}
    for e,c in raw:
        check(len(e) in (4,5) and all(type(x) is int and x>=0 for x in e) and all(x==0 for x in e[4:]),'bad exponent');e=tuple(e[:4]);q=Fraction(c);check(q and e not in p,'duplicate or zero term');p[e]=q
    return p
def rat(raw):
    n,d=map(poly,raw);check(d,'zero denominator');m=math.lcm(*(c.denominator for p in (n,d) for c in p.values()));return tuple({e:int(c*m) for e,c in p.items()} for p in (n,d))
def integer(raw):
    p=poly(raw);check(all(c.denominator==1 for c in p.values()),'noninteger');return {e:int(c) for e,c in p.items()}
def deg(p):return tuple(max((e[i] for e in p),default=0) for i in range(4))
def norm(p):return sum(map(abs,p.values()))
def expression_degrees(expr,arity,degree):
    """Cache exact componentwise degrees for repeated immutable factors."""
    high=[0]*arity
    cache={}
    for _,fs in expr:
        total=[0]*arity
        for p in fs:
            k=id(p)
            if k not in cache:cache[k]=(p,degree(p))
            for i,d in enumerate(cache[k][1]):total[i]+=d
        high=[max(a,b) for a,b in zip(high,total,strict=True)]
    return tuple(high)
def dims(expr):return expression_degrees(expr,4,deg)
def bound(expr):
    # Every occurrence still contributes to the product; only its L1
    # norm is memoized. Retain the object to prevent identity reuse.
    cache={}
    def mass(p):
        k=id(p)
        if k not in cache:cache[k]=(p,norm(p))
        return cache[k][1]
    return sum(math.prod(mass(p) for p in fs) for _,fs in expr)
class Packing:
    def __init__(self,d,b):
        self.d=tuple(x+1 for x in d);self.s=tuple(math.prod(self.d[:i]) for i in range(4));self.count=math.prod(self.d);self.w=max(1,((2*b).bit_length()+7)//8);self.B=1<<(8*self.w);self.cache={}
    def enc(self,p):
        if id(p) in self.cache:return self.cache[id(p)][1]
        n=(1+sum(x*y for x,y in zip(deg(p),self.s)))*self.w;pos=bytearray(n);neg=bytearray(n)
        for e,c in p.items():
            check(all(x<d for x,d in zip(e,self.d)) and abs(c)<self.B//2,'packing bound');i=sum(x*y for x,y in zip(e,self.s))*self.w;(pos if c>=0 else neg)[i:i+self.w]=abs(c).to_bytes(self.w,'little')
        v=Z(bytes(pos))-Z(bytes(neg));self.cache[id(p)]=(p,v);return v
    def eval(self,expr):
        r=Z()
        for sg,fs in expr:
            check(sg in (-1,1),'invalid expression sign')
            if any(not p for p in fs):continue
            v=self.enc(fs[0]) if fs else self.enc(ONE)
            for p in fs[1:]:v=v*self.enc(p)
            r=r+v if sg==1 else r-v
        return r
    def decode(self,v,cap):
        raw=v.bytes();check(len(raw)<=self.count*self.w,'quotient overflow');carry=0;out={};sg=-1 if v.v.size<0 else 1
        # Above the last stored digit, at most one additional zero slot
        # is needed to consume a signed-digit carry. Never pass the box.
        occupied=(len(raw)+self.w-1)//self.w
        for i in range(min(self.count,occupied+1)):
            x=int.from_bytes(raw[i*self.w:(i+1)*self.w],'little')+carry
            if x>=self.B//2:x-=self.B;carry=1
            else:carry=0
            if x:
                e=tuple(i//s%d for s,d in zip(self.s,self.d));check(all(a<=b for a,b in zip(e,cap)),'degree bound');out[e]=sg*x
        check(not carry,'carry overflow');return out

def equal(lhs,rhs):
    expr=lhs+[(-s,fs) for s,fs in rhs];check(not Packing(dims(expr),bound(expr)).eval(expr),'polynomial identity mismatch')
def recover(num,den,cap,height):
    qnorm=math.prod(d+1 for d in cap)*height;ctx=Packing(tuple(max(n,d+c) for n,d,c in zip(dims(num),dims(den),cap)),bound(num)+bound(den)*qnorm)
    d=ctx.eval(den);q=ctx.decode(ctx.eval(num).quotient(d),cap);check(all(abs(c)<=height for c in q.values()),'height bound')
    equal(num,[(s,fs+[q]) for s,fs in den]);return q

def verify(bundle):
    with bundle.open('rb') as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle) as z:
        check(z.namelist().count(MEMBER)==1,'missing or duplicate archive member')
        raw=z.read(MEMBER)
    check(sha(raw)==ARCHIVE,'archive hash')
    with ZipFile(BytesIO(raw)) as z:
        hashes={}
        def get(n):
            path=PREFIX+n
            check(z.namelist().count(path)==1,'missing or duplicate '+n)
            b=z.read(path);hashes[n]=sha(b);return json.loads(b)
        g=get('upstream/inputs/graph193.json');w=get('weights.json');scaled=get('scaled-weights.json');normal=get('upstream/normalization.json')
        # Independently regenerated phi is pinned by the preceding graph receipt.
        (n0,d0),(n1,d1)=map(rat,w['phi']);c,e=rat(g['cg']);p,q=rat(g['p1'])
        # Norm of phi0+phi1*m in m^2+cg*m-A=0.
        K=[(1,[e,n0,n0,d1,d1]),(-1,[c,n0,n1,d0,d1]),(-1,[A,e,n1,n1,d0,d0])];den=[(s,fs+[q]) for s,fs in K]
        nums=[[(1,[e,d0,d1,p,n0,d1]),(-1,[e,d0,d1,q,n1,d0])],[(1,[d0,d1,e,q,n0,d1]),(-1,[d0,d1,p,c,n0,d1]),(-1,[d0,d1,p,A,e,n1,d0])]]
        rebuilt=[];results=[]
        for i,(num,pair) in enumerate(zip(nums,w['theta'],strict=True)):
            old,d=map(integer,pair);new=recover([(s,fs+[d]) for s,fs in num],den,deg(old),max(map(abs,old.values())));check(new==old,'inverse weight mismatch');rebuilt.append((new,d));results.append({'weight':i,'numerator_terms':len(new),'denominator_terms':len(d)});print('PASS regenerated inverse weight',i,len(new),flush=True)
        sn,sd=map(integer,scaled['factor']);check(integer(scaled['chi'])==integer(normal['odd_scales'][0])==integer(normal['odd_scales'][1]),'chi mismatch');cd=integer(g['cg'][1]);factors=[]
        for i,((n,d),entries) in enumerate(zip(rebuilt,scaled['numerators'],strict=True)):
            old=integer(entries);new=recover([(1,[n,sd])],[(1,[d,sn,cd,cd])],deg(old),max(map(abs,old.values())));check(new==old,'primitive weight mismatch');factors.append({'weight':i,'numerator_terms':len(new)});print('PASS regenerated primitive weight',i,len(new),flush=True)
        return {'scope':'exact inverse and primitive weight numerator regeneration at fixed archive denominator normalization; original phi independently regenerated in preceding receipt; bulk W and trace remain','bundle_sha256':BUNDLE,'upstream_archive_sha256':ARCHIVE,'member_sha256':hashes,'inverse_weights':results,'primitive_weights':factors,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1])),indent=2))
