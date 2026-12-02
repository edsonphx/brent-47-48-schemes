#!/usr/bin/env python3
"""Rebuild marked Q_res over F_3943 from raw rational reference inputs.
No imports from the certificate generator. This checks the marked coefficient
map, not the full-field identities or existence of regular lifts.
Usage: python independent_residual_rebuild.py /path/to/extracted/actual_anchor_archive
"""
import argparse
import json
from fractions import Fraction
from pathlib import Path
import numpy as np
from independent_residual_minor import check, P, NAMES

EYE = np.eye(8, dtype=np.int64)
Z8 = np.zeros((8,8), dtype=np.int64)
POS = [[(i,j) for i in range(8) for j in range(8) if (i//4+j//4)%2==g] for g in (0,1)]

def reduce(a):
    def f(x):
        q = Fraction(str(x))
        return q.numerator * pow(q.denominator,-1,P) % P
    return np.vectorize(f, otypes=[np.int64])(a)

def mm(*factors):
    out = factors[0]
    for f in factors[1:]:
        out = (out @ f) % P
    return out

def comm(a,b):
    return (mm(a,b)-mm(b,a)) % P

def elimination(a, rhs=None):
    """Gauss-Jordan on columns in their recorded order; retain row labels."""
    a = np.array(a, dtype=np.int64) % P
    n,m = a.shape
    if rhs is not None:
        a = np.concatenate((a,np.array(rhs,dtype=np.int64)%P), axis=1)
    labels = list(range(n)); rows=[]; cols=[]
    k=0
    for j in range(m):
        z = next((i for i in range(k,n) if a[i,j]),None)
        if z is None:
            continue
        a[[k,z]]=a[[z,k]]; labels[k],labels[z]=labels[z],labels[k]
        a[k] = a[k]*pow(int(a[k,j]),-1,P)%P
        for i in range(n):
            if i!=k and a[i,j]:
                a[i] = (a[i]-int(a[i,j])*a[k])%P
        rows.append(labels[k]); cols.append(j); k+=1
        if k==n:
            break
    return rows,cols,a

def inverse(a):
    n=len(a); identity=np.eye(n,dtype=np.int64)
    _,c,b=elimination(a,identity)
    assert len(c)==n and np.array_equal(b[:,:n],identity)
    result=b[:,n:]
    assert np.array_equal(mm(a,result),identity)
    return result

def pack(a,g):
    return np.array([a[i,j] for i,j in POS[g]],dtype=np.int64)

def unit(i,j):
    a=Z8.copy(); a[i,j]=1; return a

def combine(W,a):
    return (W @ a.reshape(8,64)%P).reshape(4,8,8)

def permute(a,mode):
    return a if mode==0 else a.transpose((mode,3-mode,0))

def build(root):
    base=root/'spectral'/'reference_groups'
    src=json.loads((base/'inputs'/'small_sources.json').read_text())[2]
    assert src['base']==[3,5,2,3,2,-1] and src['u']=='1'
    T=reduce(np.array(src['T'])); T[:,6]=(T[:,6]+3*T[:,7])%P
    lines=(base/'moving_exact_input.txt').read_text().splitlines()
    velocity=[reduce(np.array([line.split() for line in lines[k:k+4]])).reshape(4,8,8) for k in (7,12)]
    normal=np.concatenate((velocity[0],np.zeros((4,8,8),dtype=np.int64)))
    Wtop=np.eye(8,dtype=np.int64)[:4]; Wlow=np.eye(8,dtype=np.int64)[4:]
    Wupper=reduce(np.array([
      ['1','1','0','0','-23539650/163231792','-445404726/163231792','0','0'],
      ['0','1','0','0','7357125/163231792','30896775/163231792','0','0'],
      ['0','0','1','0','0','0','-10298925/16788349','-28427022/16788349'],
      ['0','0','0','1','0','0','-24050625/33576698','92749725/33576698']]))
    reflected=reduce(np.array(json.loads((base/'reflection.json').read_text())))
    cases=[(Wlow,0,None),(Wtop,0,velocity[0]),(Wtop,0,velocity[1]),(Wupper,0,None),(reflected,0,None)]
    for mode in (1,2):
        for k in (0,2):
            W=np.zeros((4,8),dtype=np.int64)
            W[0,k]=1; W[0,k+1]=P-1; W[1,k+1]=1; W[2,k+4]=1; W[3,k+5]=1
            cases.append((W,mode,None))
    with np.load(base/'inputs'/'donor-anchor-3943-2.npz',allow_pickle=False) as archive:
        omitted=archive['omit'].tolist()
        assert len(omitted)==84 and len(set(omitted))==84
    errors=[]
    for n in omitted:
        k,l=divmod(n,32); err=np.zeros((8,8,8),dtype=np.int64)
        i,j=POS[(k//2)%2][l];err[k,i,j]=1;errors.append(err)
    result=[]
    for W,mode,moving in cases:
        R,G=[combine(W,permute(t,mode)) for t in T]
        Y=(R+G)%P; Yi=inverse(Y[0]); a,b,c=mm(Y[1:],Yi)
        if moving is not None:
            reg=moving
        elif mode:
            reg=R.copy();assert not reg[:,:,:4].any()
            reg[:,:,:4]=combine(W,permute(normal,mode))[:,:,:4]
        else:
            reg=R
        F=mm(reg,inverse(reg[0])); D=mm(G,inverse(G[0])); B=(F-D)%P
        Bi=inverse(B[2]); X=mm(B[1],Bi); Z=mm(B[3],Bi)
        U=mm(reg[0] if moving is not None else R[0],Yi)
        V=EYE if moving is not None else (EYE-U)%P
        C=mm(B[2],(mm(V,F[2],U)-mm(U,D[2],V))%P); Ci=inverse(C)
        Dstar=mm(B[2],F[2] if moving is not None else (mm(V,F[2])+mm(U,D[2]))%P,Bi)
        assert not comm(X,Z).any()
        assert not ((comm(a,Z)+comm(X,c)+mm(Z,b,X)-mm(X,b,Z))%P).any()
        J=[]
        for g in (1,0):
            for i,j in POS[g]:
                dx,dz=(unit(i,j),Z8) if g else (Z8,unit(i,j))
                f1=(comm(dx,Z)+comm(X,dz))%P
                f2=(comm(a,dz)+comm(dx,c)+mm(dz,b,X)+mm(Z,b,dx)-mm(dx,b,Z)-mm(X,b,dz))%P
                J.append(np.r_[pack(f1,1),pack(f2,0)])
        J=np.array(J).T; rows,cols,_=elimination(J);assert len(cols)==46
        H=[]
        for error in errors:
            E=combine(W,permute(error,mode))
            u,v,w=mm((E[1:]-mm(np.array([a,b,c]),E[0]))%P,Yi)
            N=(-comm(u,c)-comm(a,w)+mm(X,(comm(v,c)+comm(b,w))%P)-mm(Z,(comm(v,a)+comm(b,u))%P))%P
            K=mm(N,Ci)
            d=(comm(u,Z)+comm(X,w)+mm(Z,v,X)-mm(X,v,Z))%P
            second=(-mm(K,Dstar)-(0 if moving is not None else d))%P
            H.append(np.r_[pack(K,1),pack(second,0)])
        H=np.array(H).T
        L=mm(J[:,cols],inverse(J[np.ix_(rows,cols)]))
        Q=(H-mm(L,H[rows]))%P
        assert not Q[rows].any()
        result.append(Q)
    Q=np.vstack(result)
    with np.load(base/'rank_stack.npz',allow_pickle=False) as archive:
        assert tuple(archive['names'].tolist())==NAMES
        assert np.array_equal(Q,archive['Q']), 'marked coefficient mismatch'
    out=check(root)
    out.update({'groups':len(cases),'coefficient_entries_rebuilt':int(Q.size),
                'entrywise_match':True,'scope':'marked coefficient reconstruction and minor only; not full-field symbolic compatibility or external peer review'})
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path)
    print(json.dumps(build(parser.parse_args().root),indent=2))
