#!/usr/bin/env python3
"""Bind the original ambient embedding and external weights to Lean source.
Reuses the independently matched line chart, and reconstructs all original
marked factor coordinates without executing an archived verifier.
Usage: script BUNDLE.zip [CHECKOUT]. Requires SymPy and NumPy.
"""
import ast,hashlib,json,math,re,sys
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import numpy as np
from sympy import QQ
from sympy.polys.fields import field
from verify_incidence_archive import BUNDLE,OUTER,INNER,BASE,PINS,BLOBS,check,sha,gitblob,member,verify as verify_incidence
EMBED=['39f0464f69456ed9c0d474276482fd22eef653e4','79a0fc76cfe6090d5bdad67858d8d2b19ab81549','8e8dd3526aa92beb4a69d684109b6e0e890474c6']
def verify(bundle,checkout):
    incidence=verify_incidence(bundle,checkout)
    with ZipFile(bundle)as z:a=member(z,OUTER)
    check(sha(a)==PINS[OUTER],'ambient archive hash')
    with ZipFile(BytesIO(a))as z:inner_bytes=member(z,INNER)
    check(sha(inner_bytes)==PINS[INNER],'source archive hash')
    hashes={};blobs={**BLOBS,**{f'Embedding{i}.lean':v for i,v in enumerate(EMBED)}};source={}
    for n,h in blobs.items():
        raw=(checkout/'lean/Brent/Paper2/Archive/Ambient'/n).read_bytes();check(gitblob(raw)==h,'Lean blob '+n);source[n]=raw.decode()
    F,*ts=field('a,b,d,e,f,g',QQ);env=dict(zip('abdefg',ts,strict=True));a,b,d,e,f,g=ts
    def formula(s,values):
        def go(t):
            if isinstance(t,ast.Name):return values[t.id]
            if isinstance(t,ast.Constant)and type(t.value)is int:return F(t.value)
            if isinstance(t,ast.UnaryOp)and isinstance(t.op,ast.USub):return -go(t.operand)
            if isinstance(t,ast.BinOp):
                v,w=go(t.left),go(t.right)
                if isinstance(t.op,ast.Add):return v+w
                if isinstance(t.op,ast.Sub):return v-w
                if isinstance(t.op,ast.Mult):return v*w
                if isinstance(t.op,ast.Div):return v/w
                if isinstance(t.op,ast.Pow):
                    check(isinstance(t.right,ast.Constant)and type(t.right.value)is int and t.right.value>=0,'exponent');return v**t.right.value
            raise ValueError('unknown Lean expression '+s)
        return go(ast.parse(re.sub(r'\bc\s+','',s).strip().replace('^','**'),mode='eval').body)
    def fraction(raw):
        def poly(entries):
            v={}
            for ex,c in entries:
                ex=tuple(ex);check(len(ex)==6 and all(type(i)is int and i>=0 for i in ex)and ex not in v,'polynomial exponent');v[ex]=QQ(c)
            return F(F.ring.from_dict(v))
        n,q=map(poly,raw);check(q,'zero denominator');return n/q
    def mark(v):
        q=sum(v.denom.values(),QQ.zero);check(q,'vanishing denominator');return sum(v.numer.values(),QQ.zero)/q
    def rows(block):return [s.split(',')for s in re.findall(r'!\[([^\[\]]+)\]',block)]
    with ZipFile(BytesIO(inner_bytes))as z:
        def read(n,prefix=BASE):
            raw=member(z,prefix+n);hashes[prefix+n]=sha(raw);return raw
        cert=json.loads(read('external-certificate.json'));core=json.loads(read('core-358-Q.json',BASE.rsplit('full_lift_inputs/',1)[0]+'transport_inputs/'));scan=json.loads(read('scan-inputs.json'))
        with np.load(BytesIO(read('scan-inputs.npz')),allow_pickle=False)as q:point=q['sparse'];check(point.shape==(48,3,16)and point.dtype.kind=='i','sparse point shape')
        check(scan['sparse']['target_scale']==4,'tensor scale')
        embeddings=[];pivots=[]
        for m,den in enumerate((b*b*e,e*e*f*g,a*b*f)):
            mode=cert['core_subspaces'][m];ps=[i for i,_ in mode];check(ps==core['pivots'][m]and len(ps)==len(set(ps))==8,'pivot inventory');pivots.append(ps)
            original=[[fraction(mode[j][1][str(i)])if str(i)in mode[j][1]else F.zero for j in range(8)]for i in range(16)]
            block=source[f'Embedding{m}.lean'];lits=rows(block);check(len(lits)==16 and all(len(r)==8 for r in lits),'embedding shape');actual=[[formula(s,{**env,'B':den})/den for s in r]for r in lits]
            check(actual==original,f'generic embedding {m}');check([[actual[i][j]for j in range(8)]for i in ps]==[[F(int(i==j))for j in range(8)]for i in range(8)],'pivot identity');embeddings.append(actual)
        print('PASS all 384 generic embedding entries and 24 pivots',flush=True)
        outer=source['Outer.lean'];labels=list(map(int,re.search(r'def exteriorLabels.*?!\[([^\]]+)\]',outer).group(1).split(',')));core_labels=list(map(int,re.search(r'def coreLabels.*?!\[([^\]]+)\]',outer).group(1).split(',')));check(core_labels==core['core_term_indices'],'core label binding');check(set(labels)==set(map(int,cert['external_weights'])),'weight inventory')
        weights=outer.split('def weightFactors ')[1].split('def weightDen ')[0];weights=re.search(r'!\[([^\]]+)\]',weights).group(1).split(',');tmap={f't{i}':v for i,v in enumerate(ts)}
        def tformula(s):return formula(re.sub(r't\s+(\d+)',r't\1',s),tmap)
        factors=list(map(tformula,weights));check(len(factors)==9 and all(mark(w) for w in factors),'weight factors');excluded=outer.split('def weightExcluded ')[1].split('def weightNumer ')[0];excluded=[list(map(int,s.split(',')))if s else []for s in re.findall(r'\[([^\[\]]*)\]',excluded)];nums=outer.split('def weightNumer ')[1].split('def weightCleared ')[0];nums=list(map(tformula,re.search(r'!\[([^\]]+)\]',nums).group(1).split(',')));check(len(excluded)==len(nums)==32,'weight shape');ws=[]
        for q,ex,num in zip(labels,excluded,nums,strict=True):
            check(len(ex)==len(set(ex))and all(0<=i<9 for i in ex),'factor index');w=num/math.prod((factors[i]for i in ex),start=F.one);check(w==fraction(cert['external_weights'][str(q)]),'external weight '+str(q));check(mark(w)==1,'external mark');ws.append(w)
        print('PASS all 32 generic exterior weights',flush=True)
        lines=[]
        for m in range(3):
            sides=[]
            for side in range(2):
                block=re.search(rf'def l{m}{side} \(x y : S\) : L :=\s*([\s\S]+?)(?=\ndef )',source['Lines.lean']).group(1);sides.append([[formula(s,{'x':ts[2*m],'y':ts[2*m+1]})/ts[2*m+1-side]for s in row]for row in rows(block)])
            lines.append(sides)
        ids=[list(map(int,row))for row in rows(outer.split('def lineIds ')[1].split('def constants ')[0])];cs=[[formula(x,{})for x in row]for row in rows(outer.split('def constants ')[1].split('def weightFactors ')[0])];check(len(ids)==len(cs)==32,'outer shape');outer_count=0
        for q,idx,const,w in zip(labels,ids,cs,ws,strict=True):
            for m in range(3):
                L=lines[m][0][idx[2*m]];R=lines[(m+1)%3][1][idx[2*m+1]]
                if m==2:L,R=R,L
                values=[u*v for u in L for v in R];first=next(i for i in range(16)if point[q,m,i]);c=F(int(point[q,m,first]))/F(mark(values[first]));check(c==const[m],'outer scale '+str(q))
                check([mark(c*v*(w if m==2 else F.one))for v in values]==[QQ(int(v))for v in point[q,m]],'outer marked factor');outer_count+=16
        core_count=0
        for q,t in enumerate(core_labels):
            for m in range(3):
                v=core['base_core_factors'][q][m];check(len(v)==8,'core width');check([sum((mark(x)*QQ(y)for x,y in zip(r,v,strict=True)),QQ.zero)for r in embeddings[m]]==[QQ(int(x))for x in point[t,m]],'core marked factor');core_count+=16
        print('PASS all 96 exterior normalizations and 2304 original marked factor coordinates',flush=True)
        return {'scope':'literal generic ambient embedding and weights, original sparse mark and exterior factor normalizations; source incidence independently regenerated first; not independent derivation of the archived generic core-subspace/weight choice','bundle_sha256':BUNDLE,'archive_sha256':PINS,'member_sha256':hashes,'lean_blobs':blobs,'generic_embedding_entries':384,'pivots':24,'generic_external_weights':32,'exterior_normalizations':96,'exterior_marked_coordinates':outer_count,'core_marked_coordinates':core_count,'mismatches':0,'lean_kernel_receipt':False}
if __name__=='__main__':
    if not 2<=len(sys.argv)<=3:raise SystemExit(__doc__)
    print(json.dumps(verify(Path(sys.argv[1]),Path(sys.argv[2])if len(sys.argv)==3 else Path(__file__).resolve().parents[1]),indent=2))
