#!/usr/bin/env python3
"""Independently solve the archived triangular line chart and compare its
48 lines, 96 pairings, and all exterior line labels to pinned Lean source.
Usage: script BUNDLE.zip [CHECKOUT]; requires SymPy. No Lean execution.
"""
import ast,gzip,hashlib,json,re,sys
from collections import Counter
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import sympy as S
from sympy import QQ
from sympy.polys.fields import field
BUNDLE='ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992'
OUTER='characteristic-zero/archives/DPS48_ambient_marked_reduction.zip'
INNER='DPS48_ambient_marked_reduction/inputs/ambient-source.zip'
BASE='agent_5_cycle_001_ambient_germ_equivalence/cycle120/full_lift_inputs/'
PINS={OUTER:'4b7e89022fa2dfbfbae6cd9c0b390e02d9dfd9fea60e0e510a2b6e5fae5fbb50',INNER:'a59da6cf61e5e4d5d9feda5395cf30d18a4ae88848fb6fb291299251351915e8'}
BLOBS={'Lines.lean':'d500a92978266c63e906f27927b8eaf6efc1f900','Outer.lean':'c63d80c8a25a68df67b5e7a444f61f8c5ec081e7'}
def check(ok,msg):
    if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def gitblob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def member(z,n):
    check(z.namelist().count(n)==1,'missing/duplicate '+n);return z.read(n)
def verify(bundle,checkout):
    with bundle.open('rb')as f:check(hashlib.file_digest(f,'sha256').hexdigest()==BUNDLE,'bundle hash')
    with ZipFile(bundle)as z:a=member(z,OUTER)
    check(sha(a)==PINS[OUTER],'ambient archive hash')
    with ZipFile(BytesIO(a))as z:b=member(z,INNER)
    check(sha(b)==PINS[INNER],'source archive hash')
    source={};source_hashes={}
    for n,h in BLOBS.items():
        raw=(checkout/'lean/Brent/Paper2/Archive/Ambient'/n).read_bytes();check(gitblob(raw)==h,'Lean source blob '+n);source[n]=raw.decode();source_hashes[n]=sha(raw)
    with ZipFile(BytesIO(b))as z:
        hashes={}
        def read(n):
            raw=member(z,BASE+n);hashes[n]=sha(raw);return json.loads(gzip.decompress(raw)if n.endswith('.gz')else raw)
        cfg=read('full-constraints.json');lines=[];sub_count=0
        F,x,y=field('x,y',QQ)
        def value(v):return F(QQ(str(v)))
        def eval_formula(s):
            def go(t):
                if isinstance(t,ast.Name):return {'x':x,'y':y}[t.id]
                if isinstance(t,ast.Constant)and type(t.value)is int:return F(t.value)
                if isinstance(t,ast.UnaryOp)and isinstance(t.op,ast.USub):return -go(t.operand)
                if isinstance(t,ast.BinOp):
                    a,b=go(t.left),go(t.right)
                    if isinstance(t.op,ast.Add):return a+b
                    if isinstance(t.op,ast.Sub):return a-b
                    if isinstance(t.op,ast.Mult):return a*b
                    if isinstance(t.op,ast.Div):return a/b
                raise ValueError('unknown formula '+s)
            return go(ast.parse(re.sub(r'\bc\s+','',s),mode='eval').body)
        for m in range(3):
            meta=read(f'line-incidence-{m}.json');data=read(f'line-incidence-{m}.json.gz');check(meta['vertex']==m and not data['residuals'],'vertex or residual');n=data['nvars'];subs=data['substitutions'];removed=[i for i,a,b in subs];check(len(set(removed))==len(removed)and all(0<=i<n for i in removed),'substitution inventory');free=sorted(set(range(n))-set(removed));check(len(free)==2 and meta['remaining_variables']==2,'free coordinates');V=dict(zip(free,[x,y],strict=True));sub_count+=len(subs)
            def polynomial(terms):
                out=F.zero;seen=set()
                for ex,c in terms:
                    key=tuple(tuple(t)for t in ex);check(key not in seen and len({j for j,k in ex})==len(ex),'duplicate monomial');seen.add(key);term=value(c)
                    for j,k in ex:check(j in V and type(k)is int and k>=0,'nontriangular exponent');term*=V[j]**k
                    out+=term
                return out
            for i,a,b in reversed(subs):
                den=polynomial(a);check(den,'zero triangular denominator');V[i]=polynomial(b)/den
            check(len(V)==n,'incomplete substitution');ix=meta['normalized_coordinate_indices'];check(len(ix)==n and len({tuple(k)for k in ix})==n,'coordinate index inventory');X={tuple(k):V[i]for i,k in enumerate(ix)};C={tuple(k):value(v)for k,v in meta['constants']};check(len(C)==64,'constant inventory');B=S.Matrix(meta['basis_matrix']);check(B.shape==(4,4)and B.det()!=0,'basis');sides=[]
            for side,M in enumerate((B,B.inv().T)):
                rows=[]
                for i in range(8):
                    v=[]
                    for k in range(4):
                        q=(side,i,k);c=C[q] if C[q] or q not in X else F.one;v.append(c*X.get(q,F.one))
                    rows.append([sum((value(M[j,k])*v[k]for k in range(4)),F.zero)for j in range(4)])
                block=re.search(rf'def l{m}{side} \(x y : S\) : L :=\s*([\s\S]+?)(?=\ndef )',source['Lines.lean']).group(1)
                lits=re.findall(r'!\[([^\[\]]+)\]',block);check(len(lits)==8,'Lean line count')
                expected=[[eval_formula(s)/(y if side==0 else x)for s in l.split(',')]for l in lits]
                check(all(len(row)==4 for row in expected),'Lean line width');check(rows==expected,f'line formula mismatch {m},{side}');sides.append(rows)
                for row in rows:
                    for v in row:check(sum(v.denom.values(),QQ.zero)!=0,'marked line denominator')
            lines.append(sides)
        print('PASS 192 exact rational line coordinates and 45 triangular substitutions',flush=True)
        # Reconstruct the original ordered group-to-vertex assignment and all incidences.
        lookup={};counts=[[0,0]for _ in range(3)]
        for group in cfg['groups']:
            i,side=group[0];m=(i%3+side)%3;k=counts[m][side];counts[m][side]+=1
            for i0,s0 in group:
                key=(i0,s0);check(key not in lookup and s0==side and (i0%3+s0)%3==m,'group partition');lookup[key]=(m,side,k)
        check(counts==[[8,8]]*3 and len(lookup)==192,'group inventory')
        observed=[set()for _ in range(3)]
        for a,b in cfg['incidences']:
            m,s,i=lookup[tuple(a)];n,t,j=lookup[tuple(b)];check(m==n and s!=t,'incidence sides');i,j=(i,j)if s==0 else(j,i);check((i,j)not in observed[m],'duplicate incidence');observed[m].add((i,j));check(not sum((p*q for p,q in zip(lines[m][0][i],lines[m][1][j],strict=True)),F.zero),'nonzero incidence')
        block=source['Lines.lean'].split('def pairs ')[1].split('def pairing ')[0];p=[tuple(map(int,g))for g in re.findall(r'\((\d+),(\d+)\)',block)];check(len(p)==96,'Lean pairs count');check(observed==[set(p[32*m:32*m+32])for m in range(3)],'original pair inventory mismatch')
        outer=source['Outer.lean'];labels=list(map(int,re.search(r'def exteriorLabels.*?!\[([^\]]+)\]',outer).group(1).split(',')));core=list(map(int,re.search(r'def coreLabels.*?!\[([^\]]+)\]',outer).group(1).split(',')));block=outer.split('def lineIds ')[1].split('def constants ')[0];ids=[list(map(int,g.split(',')))for g in re.findall(r'!\[([^\[\]]+)\]',block)];check(len(ids)==len(labels)==32 and set(core)|set(labels)==set(range(48))and not set(core)&set(labels),'label partition');check(set(lookup)=={(3*q+m,s)for q in labels for m in range(3)for s in range(2)},'original exterior labels')
        for q,row in zip(labels,ids,strict=True):
            actual=[lookup[(3*q+m,s)][2]for m in range(3)for s in range(2)];check(row==actual,'exterior line label mismatch '+str(q))
        print('PASS 48 original shared groups, all 96 rational incidence pairs and 192 exterior line labels',flush=True)
        return {'scope':'fresh original triangular line-coordinate reconstruction and full generic incidence/group/label correspondence with pinned Lean literals; excludes downstream embedding and weight reconstruction','bundle_sha256':BUNDLE,'archive_sha256':PINS,'member_sha256':hashes,'lean_blobs':BLOBS,'lean_sha256':source_hashes,'line_coordinates':192,'triangular_substitutions':sub_count,'shared_groups':48,'incidence_pairs':96,'exterior_labels':192,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if not 2<=len(sys.argv)<=3:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1]),Path(sys.argv[2])if len(sys.argv)==3 else Path(__file__).resolve().parents[1]),indent=2))
