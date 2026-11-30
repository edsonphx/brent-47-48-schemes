#!/usr/bin/env python3
"""Generate exact Lean transport certificates from original archive inputs.
Usage: python generate_transport_lean.py /path/to/cycle120/transport_inputs /path/to/repo
Python produces data only; Lean checks the identities."""
from pathlib import Path
import json, sys, hashlib
from sympy.polys.rings import ring
from sympy import QQ

src=Path(sys.argv[1]); root=Path(sys.argv[2]); out=root/'lean/Brent/Paper2/Archive/Transport';out.mkdir(parents=True,exist_ok=True)
core_path=src/'core-358-Q.json';cert_path=src/'core-transport-pade.json'
core=json.loads(core_path.read_text());cert=json.loads(cert_path.read_text())
R,*v=ring('t0,t1,t2,t3,t4,t5',QQ)
def poly(a):return R.from_dict({tuple(e):QQ(c) for e,c in a})
def exact(a,b):
    q,r=divmod(a,b);assert not r;return q
def val(p):return sum(p.values(),QQ.zero)
S,Sd=map(poly,cert['scaling']);assert Sd==R.one and val(S)==1
T=[tuple(map(poly,x)) for x in core['tensor']];Ts=[exact(S*a,b) for a,b in T]
C={int(i):tuple(map(poly,x)) for i,x in cert['coefficients'].items()};assert set(C)<=set(range(198))-{194}
L=R.one
for n,d in C.values(): L=exact(L*d,L.gcd(d)).monic()
assert val(L)==-8
C=[C.get(i,(R.zero,R.one)) for i in range(198)];A=[exact(L*n,d) for n,d in C]
assert all(val(d) for n,d in T+C)
D=[];di={}
def lookup(p):
    k=tuple(sorted((tuple(e),str(c))for e,c in p.items()))
    if k not in di:di[k]=len(D);D.append(k)
    return di[k]
sid,lid=lookup(S),lookup(L)
TN,TD,TS=([lookup(x) for x in y] for y in ([n for n,d in T],[d for n,d in T],Ts))
CN,CD,CA=([lookup(x) for x in y] for y in ([n for n,d in C],[d for n,d in C],A))
ns='Brent.Paper2.Archive.ActualTransport'
def write(name,body,imports):
    (out/(name+'.lean')).write_text(''.join('import '+s+'\n'for s in imports)+'\nnamespace '+ns+'\nopen SparseRat TransportCheck\nopen scoped BigOperators\n\n'+body+'\nend '+ns+'\n')
base='Brent.Paper2.Archive.Transport.'
parts=[]
for start in range(0,len(D),24):
    k=start//24;name=f'Data{k:03d}';parts.append(name)
    def term(e,c):return '(!['+','.join(map(str,e))+'],('+c+' : Rat))'
    polys=['['+','.join(term(e,c) for e,c in p)+']'for p in D[start:start+24]]
    write(name,f'def data{k:03d} : Array Poly := #[\n  '+',\n  '.join(polys)+'\n]\n',['Brent.Paper2.Archive.TransportCheck'])
head=f'''/-! Original inputs: core-358-Q.json SHA256 {hashlib.sha256(core_path.read_bytes()).hexdigest()};
core-transport-pade.json SHA256 {hashlib.sha256(cert_path.read_bytes()).hexdigest()}. -/
def dictionary : Array Poly := '''+' ++ '.join(f'data{i:03d}' for i in range(len(parts)))+'\n'
head+='''def poly (i : Nat) : Poly := dictionary.getD i []
def encode (e : Equation) : Fin 512 := ⟨64*e.1.val+8*e.2.1.val+e.2.2.val, by
  have h₁ := e.1.isLt
  have h₂ := e.2.1.isLt
  have h₃ := e.2.2.isLt
  omega⟩
def decode (i : Fin 512) : Equation :=
  (Fin.ofNat 8 (i.val/64),Fin.ofNat 8 (i.val/8),Fin.ofNat 8 i.val)
theorem decode_encode : ∀ e : Equation, decode (encode e)=e := by decide
'''
for name,a in [('tn',TN),('td',TD),('ts',TS),('cn',CN),('cd',CD),('ca',CA)]:head+=f'def {name} : Array Nat := #['+','.join(map(str,a))+']\n'
head+=f'''def actual : Data where
  scale := poly {sid}
  commonDen := poly {lid}
  tensorNum e := poly (tn.getD (encode e).val 0)
  tensorDen e := poly (td.getD (encode e).val 0)
  scaled e := poly (ts.getD (encode e).val 0)
  coefficientNum i := poly (cn.getD i.val 0)
  coefficientDen i := poly (cd.getD i.val 0)
  cleared i := poly (ca.getD i.val 0)

theorem scale_mark : mark actual.scale=1 := by decide
theorem commonDen_mark : mark actual.commonDen= -8 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensor_den_mark : ∀ e : Equation, mark (actual.tensorDen e)≠0 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient_den_mark : ∀ i : Idx, mark (actual.coefficientDen i)≠0 := by decide
'''
write('Data',head,[base+p for p in parts]);checks=[]
for b in range(32):
    name=f'Check{b:02d}';checks.append(name)
    s=f'''def blockIndex{b:02d} (i : Fin 16) : Fin 512 := ⟨{16*b}+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock{b:02d} : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex{b:02d} i)))=true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock{b:02d} : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex{b:02d} i)))=true := by decide
'''
    write(name,s,[base+'Data'])
cc=[]
for b in range(11):
    name=f'Coefficient{b:02d}';cc.append(name)
    s=f'''def coeffIndex{b:02d} (i : Fin 18) : Idx := ⟨{18*b}+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficientBlock{b:02d} : ∀ i : Fin 18,
    check (coefficientError actual (coeffIndex{b:02d} i))=true := by decide
'''
    write(name,s,[base+'Data'])
body='''def blockIndex (b : Fin 32) (i : Fin 16) : Fin 512 := ⟨16*b.val+i.val,by omega⟩
def coeffIndex (b : Fin 11) (i : Fin 18) : Idx := ⟨18*b.val+i.val,by omega⟩
'''
for kind in ['tensor','transport']:
    body+=f'''theorem {kind}Blocks (b : Fin 32) (i : Fin 16) :
    check ({kind}Error actual (decode (blockIndex b i)))=true := by
  fin_cases b
'''+''.join(f'  · exact {kind}Block{b:02d} i\n'for b in range(32))
    body+=f'''theorem {kind}Checks (e : Equation) : check ({kind}Error actual e)=true := by
  let n := encode e
  let b : Fin 32 := ⟨n.val/16,by have h := n.isLt; omega⟩
  let i : Fin 16 := Fin.ofNat 16 n.val
  have h : blockIndex b i=n := by
    apply Fin.ext
    simp [blockIndex,b,i,Fin.ofNat]
    omega
  have hh := {kind}Blocks b i
  rw [h,decode_encode] at hh
  exact hh
'''
body+='''theorem coefficientBlocks (b : Fin 11) (i : Fin 18) :
    check (coefficientError actual (coeffIndex b i))=true := by
  fin_cases b
'''+''.join(f'  · exact coefficientBlock{b:02d} i\n'for b in range(11))
body+='''theorem coefficientChecks (n : Idx) : check (coefficientError actual n)=true := by
  let b : Fin 11 := ⟨n.val/18,by have h := n.isLt; omega⟩
  let i : Fin 18 := Fin.ofNat 18 n.val
  have h : coeffIndex b i=n := by
    apply Fin.ext
    simp [coeffIndex,b,i,Fin.ofNat]
    omega
  have hh := coefficientBlocks b i
  rw [h] at hh
  exact hh

theorem tensorBinding (e : Equation) := tensor_identity actual e (tensorChecks e)
theorem coefficientBinding (i : Idx) := coefficient_identity actual i (coefficientChecks i)
theorem allTransport (e : Equation) := transport_identity actual e (transportChecks e)
'''
write('Certified',body,[base+p for p in checks+cc])
print('generated',len(list(out.glob('*.lean'))),'Lean modules; dictionary',len(D),'polynomials;',sum(map(len,D)),'terms')
