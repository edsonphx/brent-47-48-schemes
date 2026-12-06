"""Exact replay at the archived six-base rational anchor, with u,a,b formal."""
import hashlib
import io
import sys
import zipfile
import sympy as s
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import QQ

with zipfile.ZipFile(sys.argv[1]) as outer:
    name = next(n for n in outer.namelist() if n.endswith('/DPS48_actual_anchor_relative_closure.zip'))
    archive = outer.read(name)
assert hashlib.sha256(archive).hexdigest() == '671eda94983d5fb0743337c570ed269f556c6c65cd2f5888e1a7457b548f8764'
with zipfile.ZipFile(io.BytesIO(archive)) as inner:
    data = inner.read('relative_source/graph_input.txt')
assert hashlib.sha256(data).hexdigest() == 'ff6b79b7093fcef67c6171afde66b192e1fb8bed970cd9cb9058777e7c23eb40'
f = io.StringIO(data.decode())
z, y = -6, -84504

def poly(cs):
    return sum(c*z**i for i,c in enumerate(cs))
assert poly(list(map(int,f.readline().split()))) == y*y

def read_poly():
    p = list(map(int,f.readline().split()))
    assert len(p) == p[0]+1
    return poly(p[1:])

def read_matrix():
    n,m = map(int,f.readline().split())
    d = read_poly()
    assert d != 0
    return s.Matrix(n,m,[s.Rational(read_poly()+y*read_poly(),d) for _ in range(n*m)])

M,R,EE = [[read_matrix() for _ in range(4)] for _ in range(3)]
ve,vo,X,Q,cg,p0,p1,mp = [read_matrix() for _ in range(8)]
assert not f.read().strip()
b,a,u = s.symbols('b a u')
D = QQ.poly_ring(b,a,u)

def dm(A):
    return DomainMatrix.from_Matrix(A.applyfunc(s.expand)).convert_to(D)

S = Q+u*(p0[0]*s.eye(8)-p1[0]*X)
mn = a*(-cg[0]-u*p1[0])+b*(u*p0[0]-3)
v = s.Matrix([[a,mn,b]])*mp
q = 1+v[0]
N1 = S*R[1]+Q*(b*M[0]-a*M[1])
N2 = q*S*R[2]+Q*(v[1]*M[2]+v[2]*M[3])
N3 = q*S*R[3]+Q*(v[3]*M[2]-v[1]*M[3])
cubic = dm(N1[:4,:4]).det()-dm(N1[4:,4:]).det()
assert len(cubic.terms()) == 18
J = dm(N1[4:,4:]).adjugate()
U = dm(N2[:4,4:])*J*dm(N3[4:,:4])-dm(N3[:4,4:])*J*dm(N2[4:,:4])
A = (dm(S[:4,:4]).adjugate()*U).to_Matrix()
for j in range(4):
    p = D.from_sympy(A[0,j])
    quo, rem = divmod(p,cubic)
    assert rem == D.zero and p == cubic*quo
    print(j, len(p.terms()), len(quo.terms()), len(rem.terms()))
print('PASS: four polynomial identities over Q[b,a,u] at fixed base; no generic-base claim.')
