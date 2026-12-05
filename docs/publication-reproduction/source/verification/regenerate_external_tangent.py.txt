#!/usr/bin/env python3
"""Regenerate the affine external tangent from the original Laurent factors.

Only the prescribed support and gauge seeds are inputs to the solve. The
archive witness is read AFTER reconstruction, for comparison. The gauge
seeds were selected from the free coordinates of the archived witness;
this is independent reconstruction of its determined coordinates, not
an independent discovery of the support or normalization. No Lean invocation.
Requires numpy and scipy. Run from any directory in a repository checkout.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
from time import monotonic

import numpy as np
from scipy.sparse import coo_matrix

ROOT = Path(__file__).resolve().parent.parent
RAW_BLOB = 'd8684b12334e95bba5ff2958c3bd6223e7ade258'
TARGET_BLOB = '369900b9f6fb1a47892e5a563f595eeb119628ef'
PIVOT_SHA = '3c459ab8384f9e58ac569155011fc5accbf8460989fddfc1f4b2ae079da046aa'
CORE = {3,16,33,39,8,24,27,34,11,18,21,31,14,37,43,47}
EXTERNAL = {4,5,7,9,10,12,15,17,19,22,23,25,35,36,40,45}
# Global scalar order: 2*(48*term + 16*mode + entry) + degree.
SEEDS = {918:8,1118:-12,1790:-4,2078:-4,2366:-12,2654:4,
         3038:-4,3518:-8,3646:-2,4222:-2,4346:8,4606:-2}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def blob(data):
    return hashlib.sha1(('blob %d\0' % len(data)).encode() + data).hexdigest()


def matrix(raw, terms):
    rows, cols, values = [], [], []
    for j,s in enumerate(terms):
        for m in range(3):
            n,p = (m+1)%3,(m+2)%3
            for a in range(16):
                u = raw[:,s,n,a]
                if not u.any():
                    continue
                for b in range(16):
                    v = raw[:,s,p,b]
                    if not v.any():
                        continue
                    for d,c in enumerate(np.convolve(u,v)):
                        if not c:
                            continue
                        for x in range(16):
                            e = [0]*3
                            e[m],e[n],e[p] = x,a,b
                            row = 6*(256*e[0]+16*e[1]+e[2])+d
                            col = 2*(48*j+16*m+x)
                            rows.extend((row,row+1))
                            cols.extend((col,col+1))
                            values.extend((int(c),int(c)))
    M = coo_matrix((values,(rows,cols)),shape=(24576,96*len(terms)),
                   dtype=np.int64).tocsr()
    M.sum_duplicates()
    M.eliminate_zeros()
    M.sort_indices()
    return M


def add(p,n,q,m):
    # Two disjoint bitsets encode coefficients 1 and -1 over F3.
    return ((p&~(q|m))|(~(p|n)&q)|(n&m),
            (n&~(q|m))|(~(p|n)&m)|(p&q))


def echelon(M):
    piv,order = {},[]
    for i in range(M.shape[0]):
        p=n=0
        for j,c in zip(M.indices[M.indptr[i]:M.indptr[i+1]],
                       M.data[M.indptr[i]:M.indptr[i+1]]):
            c=int(c)%3
            if c==1:
                p|=1<<int(j)
            elif c==2:
                n|=1<<int(j)
        trace=[]
        while p|n:
            k=(p|n)&-(p|n)
            j=k.bit_length()-1
            if j not in piv:
                sign=1 if p&k else -1
                if sign==-1:
                    p,n=n,p
                piv[j]=(p,n,i,sign,trace)
                order.append(j)
                break
            q,m,_,_,_=piv[j]
            if p&k:
                p,n=add(p,n,m,q)
                trace.append((j,-1))
            else:
                p,n=add(p,n,q,m)
                trace.append((j,1))
    return piv,order


def solve(piv,order,rhs,ncols):
    b={}
    for j in order:
        _,_,i,sgn,trace=piv[j]
        b[j]=(sgn*(int(rhs[i])+sum(f*b[k] for k,f in trace)))%3
    xp=xn=0
    out=np.zeros(ncols,dtype=np.int64)
    for j in sorted(order,reverse=True):
        p,n,*_=piv[j]
        dot=((p&xp).bit_count()+(n&xn).bit_count()
             -(p&xn).bit_count()-(n&xp).bit_count())
        c=(b[j]-dot)%3
        out[j]=c
        if c==1:
            xp|=1<<j
        elif c==2:
            xn|=1<<j
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=ROOT)
    parser.add_argument('--output',type=Path,help='write reconstructed JSON, never overwrite')
    args=parser.parse_args()
    start=monotonic()
    data=(args.root/'verification/lwh-laurent.npy').read_bytes()
    require(blob(data)==RAW_BLOB,'original Laurent table changed')
    raw=np.load(io.BytesIO(data),allow_pickle=False)
    require(raw.shape==(3,48,3,16) and raw.dtype==np.dtype('<i8')
            and int(np.abs(raw).max())<=64,'unexpected original factor layout')
    terms=sorted(CORE|EXTERNAL)
    M=matrix(raw,terms)
    require(M.shape==(24576,3072) and M.nnz==262016,'matrix inventory changed')
    # Integer sparse products below have no overflow: every iterate is
    # bounded by 242 (or a fixed seed); each exact row L1 bound is checked.
    bound=max(sum(abs(int(c)) for c in M.data[M.indptr[i]:M.indptr[i+1]])
              for i in range(M.shape[0]))
    require(bound*243<2**63,'integer sparse product could overflow')
    piv,order=echelon(M)
    free=sorted(set(range(M.shape[1]))-piv.keys())
    digest=hashlib.sha256(json.dumps(order,separators=(',',':')).encode()).hexdigest()
    require(len(order)==2990 and len(free)==82 and digest==PIVOT_SHA,
            'pivot order or rank changed')
    # No archived target vector has been loaded. The 70 other free values
    # are zero. Pivots start at zero and are recovered by the equations.
    global_index=lambda j:96*terms[j//96]+j%96
    free_map={global_index(j):j for j in free}
    require(SEEDS.keys()<=free_map.keys(),'seed does not lie in free coordinates')
    x=np.zeros(M.shape[1],dtype=np.int64)
    for k,c in SEEDS.items():
        x[free_map[k]]=c
    mod=1
    for _ in range(5):
        rhs=-(M@x)
        require(not np.any(rhs%mod),'previous lift failed')
        x+=mod*solve(piv,order,rhs//mod,M.shape[1])
        mod*=3
        require(not np.any((M@x)%mod),'inconsistent full-system lift')
    for j in order:
        if x[j]>mod//2:
            x[j]-=mod
    require(not np.any(M@x),'reconstruction fails exact integer equations')
    result=np.zeros((48,3,16,2),dtype=np.int64)
    result[terms]=x.reshape(len(terms),3,16,2)
    support={s for s in range(48) if np.any(result[s])}-CORE
    require(support==EXTERNAL,'incorrect external support')
    entries=[[i,[int(a),int(b)]] for i,(a,b) in enumerate(result.reshape(-1,2)) if a or b]
    reconstructed=(json.dumps(entries)+'\n').encode()
    # Only now inspect the original archived witness.
    target=(args.root/'verification/dps48-external-curve-Q.json').read_bytes()
    require(blob(target)==TARGET_BLOB,'archived comparison target changed')
    require(reconstructed==target,'regenerated witness differs from original bytes')
    if args.output:
        with args.output.open('xb') as f:
            f.write(reconstructed)
    print(json.dumps({
        'scope':'Independent determined-coordinate regeneration with archived free-coordinate normalization; no kernel receipt',
        'source_blob':blob(data),'source_sha256':hashlib.sha256(data).hexdigest(),
        'target_blob':blob(reconstructed),'target_sha256':hashlib.sha256(reconstructed).hexdigest(),
        'equations':M.shape[0],'unknowns':M.shape[1],'matrix_nonzeros':M.nnz,
        'rank_mod_3':len(order),'free_coordinates':len(free),
        'nonzero_free_seeds':SEEDS,'pivot_order_sha256':digest,
        'lift_modulus':mod,'row_l1_max':bound,'coefficient_max_abs':int(np.abs(x).max()),
        'all_4608_scalar_coordinates_match':True,'mismatches':0,
        'external_support_zero_based':sorted(support),'seconds':round(monotonic()-start,3)
    },indent=2))


if __name__=='__main__':
    main()
