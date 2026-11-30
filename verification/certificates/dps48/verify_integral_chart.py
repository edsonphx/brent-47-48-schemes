#!/usr/bin/env python3
"""Select an explicit nonzero 2153-square original Brent Jacobian minor.
The local-generation conclusion additionally uses the published dimension theorem.
"""
from pathlib import Path
from itertools import product
import hashlib,json
import numpy as np
import sys
P=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2]/'inputs.npz'
raw=P.read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='b00224274744026baf7c77c0269a24f91e623108'
A=np.load(P,allow_pickle=False)['DPS48']
assert A.shape==(48,3,16) and np.issubdtype(A.dtype,np.integer)
assert int(np.abs(A).max())<=8
T=np.einsum('ti,tj,tk->ijk',A[:,0],A[:,1],A[:,2])
expected=np.zeros((16,16,16),np.int64)
for i,j,k in product(range(4),repeat=3): expected[4*i+j,4*j+k,4*i+k]=16
assert np.array_equal(T,expected)
# Rows indexed (i,j,k); columns (term,mode,entry), all zero-based row major.
J=np.zeros((4096,2304),dtype=np.int8)
for t,(a,b,c) in enumerate(A%3):
    for i in range(16):
        J[:,48*t+i]=(np.eye(16,dtype=np.int8)[i,:,None,None]*b[None,:,None]*c[None,None,:]).ravel()%3
        J[:,48*t+16+i]=(a[:,None,None]*np.eye(16,dtype=np.int8)[i,None,:,None]*c[None,None,:]).ravel()%3
        J[:,48*t+32+i]=(a[:,None,None]*b[None,:,None]*np.eye(16,dtype=np.int8)[i,None,None,:]).ravel()%3

def row_bits(row):
    return tuple(int.from_bytes(np.packbits(row==k,bitorder='little').tobytes(),'little') for k in (1,2))

def add(x,y,mask):
    a,b=x;c,d=y;z=mask^(a|b);w=mask^(c|d)
    return ((z&c)|(a&w)|(b&d),(z&d)|(b&w)|(a&c))

def pivots(M):
    mask=(1<<M.shape[1])-1; basis={}; rows=[];cols=[];det=1
    for i,row in enumerate(M):
        a,b=row_bits(row)
        while a|b:
            lowest=(a|b)&-(a|b); k=lowest.bit_length()-1; value=1 if a&lowest else 2
            if k not in basis:
                basis[k]=(a,b) if value==1 else (b,a)
                rows.append(i);cols.append(k);det=det*value%3;break
            x,y=basis[k]; a,b=add((a,b),(y,x) if value==1 else (x,y),mask)
    return rows,cols,det
rows,cols,det=pivots(J)
assert len(rows)==len(cols)==2153
# Compute the selected determinant independently; the insertion order
# need not be increasing.
rows2,cols2,d2=pivots(J[np.ix_(rows,cols)])
assert len(cols2)==2153
# Row elimination never exchanges rows. Every original row of this square
# invertible matrix is independent. The final determinant is the product
# of pivot entries times the column permutation sign. Rows are already
# ordered by insertion. Earlier pivots to the right may survive, but
# sorting pivots yields upper triangular rows with these diagonal entries.
assert rows2==list(range(2153))
inversions=sum(x>y for i,x in enumerate(cols2) for y in cols2[i+1:])
d2=d2*((-1)**inversions)%3;assert d2 in (1,2)
# Independent elimination in reverse row order validates the sign and nonvanishing.
r3,c3,d3=pivots(J[np.ix_(rows[::-1],cols)])
assert len(c3)==2153
inv3=sum(x>y for i,x in enumerate(c3) for y in c3[i+1:])
d3=d3*(-1)**(inv3+2153*2152//2)%3
assert d3==d2
free=sorted(set(range(2304))-set(cols));assert len(free)==151
out={'scope':'Jacobian minor only; local generation follows from the published characteristic-zero dimension theorem','point_scale':16,'point_sha256':hashlib.sha256(raw).hexdigest(),'equation_order':'row = 256*i + 16*j + k','coordinate_order':'column = 48*term + 16*mode + entry','prime':3,'rank':len(rows),'determinant_mod3':d2,'selected_equations':rows,'dependent_coordinates':cols,'free_coordinates':free}
if len(sys.argv)>2:
    Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')
print('PASS exact constant tensor, 2153 original equations, 151 free coordinates, minor mod 3 =',d2)
