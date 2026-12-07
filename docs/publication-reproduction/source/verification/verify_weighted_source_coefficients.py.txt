#!/usr/bin/env python3
"""Independent exact weighted-source correspondence, not a Lean oracle.
Requires SymPy. No archived executable is invoked. Group by (s,r) and
compare full coefficient dictionaries over QQ[A,T,z,w]. The source and
graph inputs have the previously established original-coordinate binding.
Usage: python verification/verify_weighted_source_coefficients.py ARCHIVE_DIR
       [--root CHECKOUT] [--receipt OUTPUT]
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
from zipfile import ZipFile
from sympy import QQ
from sympy.polys.rings import ring
from sympy.polys.fields import field

PINS = {
  "PhysicalSource": "9934dd77124b72a48de5ca0563696af0f1ae2899",
  "SourceTangentAtZero": "a4c09c70feeacc2f5c47be87e7de8f620fc9d16b",
  "SourceTangentWeightedData": "684a1dd03df296073acfc79205bea8005951dc4d",
  "SourceTangentWeightedBinding": "78a0090da7105c479fba796783f8e8e67cd5365f",
  "SourceGraphScalars": "40d206e47abfce0049e3a6f7a272e1d961e5cd1a",
  "EtaEncodedData": "8537f50597a9d790e63f7baf597f2ce8ca6ea5af",
  "EtaPolynomialData": "1339d85f26145283a218d0da46b34c7a093aa477",
  "SkewProduct": "955fda800850366818106e38159203b88ddf4613",
  "EtaDivisionData": "4c08b5a63e743ad34c0c0c2253d084fa394307e3",
  "EtaCorrectionData": "1f4376a15560f3f06fc02807dbcf3c99f7ec809f",
  "ArchiveCoordinateGauge": "2120cf2e400419faee3c8ab1ba539935cf25a8e7"
}
ARCHIVES = {
  "DPS48_four_slot_provenance_audit.zip": "3291e51e191407a074c78f1258c9ceca58ae75a3d5dd1845b3d9ce725bd234d8",
  "DPS48_nonlinear_compatibility_certificate.zip": "1835c65948d54fe36d6c9d8ae2d17c2b7e4f191dc4393c172e0f09c096aa4ea7"
}
MEMBERS = {
  "source160.json": "371d088246abf58592aac8082aad7fa96651bdad7d11c0bba5b94bb69053cfdd",
  "weighted-skew189.json": "e39bc938d3fdc011c83a871a833700c8d4c720944886cbdc503d890a3ca5dce0",
  "inputs/c195/upstream/adj_input.txt": "b757bb3d060371665b4ecdab37c5bb36974e8ac5a492dab63da64f324ceee76e",
  "odd-graph-factors.json": "bb2922075b79cc1c25977f9de5fdafa0da78d8633f2becc94c6636796ed86198"
}

def sha(b):
    return hashlib.sha256(b).hexdigest()

def verify(archive_dir, root=None):
    if not __debug__:
        raise RuntimeError("Do not run with Python -O")
    if root is not None:
        for name, expected in PINS.items():
            b = (root / "lean/Brent/Paper2/Nonlinear" / (name + ".lean")).read_bytes()
            assert hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest() == expected, name
    for name, digest in ARCHIVES.items():
        assert sha((archive_dir / name).read_bytes()) == digest, name
    def raw(z, s):
        b = [z.read(n) for n in z.namelist() if n.endswith("/" + s)]
        assert b and all(x == b[0] for x in b), s
        assert sha(b[0]) == MEMBERS[s], s
        return b[0]
    with ZipFile(archive_dir / "DPS48_four_slot_provenance_audit.zip") as z, ZipFile(archive_dir / "DPS48_nonlinear_compatibility_certificate.zip") as wzip:
        S = json.loads(raw(z, "source160.json"))
        G = json.loads(raw(wzip, "odd-graph-factors.json"))
        W = json.loads(raw(z, "weighted-skew189.json"))
        adj = raw(z, "inputs/c195/upstream/adj_input.txt")
    F, a, t, zz, ww = field("A,T,z,w", QQ)
    P = F.ring
    def p0(x):
        d = {tuple(e): QQ(c) for e, c in x}
        assert len(d) == len(x) and all(len(e) == 4 and all(k >= 0 for k in e) for e in d)
        return P.from_dict(d)
    E = [[F(p0(n))/F(p0(d)) for n, d in row] for row in G["entries"][:2]]
    k = a+t*t
    sc = [-(a+1)/k, k/(a*(a+1)), k/(t*(a+1)), -t*(a+1)/(a*k)]
    Ep = [[((zz+2)/zz)*sc[j]*((-a if h == 0 else 1)*E[h^1][j^1])
           for j in range(4)] for h in range(2)]
    cden = ww*(a-t)*(t+1)*(ww+zz)*(zz+2)
    cn = (a-t)**2*(ww+zz)**2*(zz+2)-a*(t+1)**2*ww**2*(zz+2)-4*a*t*zz
    assert cn/cden == F(p0(W["c"][0]))/F(p0(W["c"][1]))
    R, A, T, s, r = ring("A,T,s,r", QQ)
    def source(p):
        d = {tuple(e): QQ(c) for e, c in p}
        assert len(d) == len(p)
        return R.from_dict(d)
    D = source(S["den"])
    assert D == A*T*(A+1)*(A+T*T)*(s+r)*(s*r+1)
    # The upper-left even blocks require no archive gauge sign changes.
    H = [[[source(S["polynomial_T0"][h][8*i+j]) for j in range(4)]
          for i in range(4)] for h in range(2)]
    O = [[R.zero for j in range(4)] for i in range(4)]
    O[0][2] = s*T*(r+1)
    O[0][3] = -r*(s-1)
    O[1][2] = (A+1)*r*T*(s-1)
    O[1][3] = (A+1)*r*(r+1)
    for i, j in itertools.combinations(range(4), 2):
        O[j][i] = -O[i][j]
    def mm(X, Y):
        return [[sum((a*b for a,b in zip(row,col)), R.zero)
                 for col in zip(*Y)] for row in X]
    OH = [mm(O,h) for h in H]
    HTO = [mm(list(zip(*h)),O) for h in H]
    HH = [[mm(list(zip(*h)),q) for q in OH] for h in H]
    lines = iter(adj.decode().splitlines())
    blocks = []
    for line in lines:
        d = {}
        count = int(line)
        assert count >= 0
        for _ in range(count):
            *e, c = map(int,next(lines).split())
            assert len(e) == 7 and all(v >= 0 for v in e) and tuple(e) not in d and c
            d[tuple(e)] = c
        blocks.append(d)
    assert len(blocks) == 19 and len(blocks[-1]) == 332 and all(e[-1] == 0 for e in blocks[-1])
    eta = {}
    for (es,er,ea,et,ez,ew,_), c in blocks[-1].items():
        eta.setdefault((es,er),P.zero)[ea,et,ez,ew] = QQ(c)
    K = A+T*T
    ds = [A,K,A*K,A+1]
    ks = [-4*(A+1)*K*s*r,2*s*(T*r+1),-2*r*(A*s+T),
          -2*r*(A+T*s),-2*A*r*(T+r),r]
    Smat = [[R.zero for j in range(4)] for i in range(4)]
    for (i,j),v in zip(itertools.combinations(range(4),2),ks):
        Smat[i][j] = ds[i]*v*ds[j]
        Smat[j][i] = -Smat[i][j]
    def split(p):
        out = {}
        for (ea,et,es,er),c in p.items():
            out.setdefault((es,er),P.zero)[ea,et,0,0] = c
        return out
    def conv(x,y):
        out = {}
        for (i,j),a in x.items():
            for (k,l),b in y.items():
                key = (i+k,j+l)
                out[key] = out.get(key,P.zero)+a*b
        return out
    # D = sourceDen; cden = cgDen; xN = -cgDen.
    # 64*A*cden*D^2*weighted = eta*D*Smat.
    # Expand each of the three source matrix products into its four
    # bilinear terms before grouping, retaining all six variables.
    receipt = []
    for i in range(4):
        for j in range(4):
            terms = []
            for l,h,le,re,m in [(1,0,Ep[1],E[0],64*a*cden),
                                 (0,0,Ep[0],E[0],64*cn),
                                 (0,1,Ep[0],E[1],64*a*cden)]:
                terms.extend([(HH[l][h][i][j],m),(-D*HTO[l][i][j],m*re[j]),
                              (-D*OH[h][i][j],m*le[i]),(D*D*O[i][j],m*le[i]*re[j])])
            terms = [(x,y) for x,y in terms if x and y]
            q = P.one
            for x,y in terms:
                q = q.lcm(y.denom)
            lhs = {}
            for x,y in terms:
                fac = y.numer*q.exquo(y.denom)
                for key,v in split(x).items():
                    lhs[key] = lhs.get(key,P.zero)+v*fac
            rhs = conv(eta,split(D*Smat[i][j]))
            keys = set(lhs)|set(rhs)
            for key in keys:
                assert lhs.get(key,P.zero) == q*rhs.get(key,P.zero), (i,j,key)
            receipt.append({"i":i,"j":j,"source_slots":len(keys),
                            "common_graph_denominator_terms":len(q),
                            "lhs_terms":sum(map(len,lhs.values())),
                            "rhs_terms":sum(map(len,rhs.values()))})
    return {"archives":ARCHIVES,"members":MEMBERS,"reviewed_lean_blobs":PINS,
            "checkout_pins_verified":root is not None,"entries":receipt,
            "scope":"Independent exact full-field coefficient correspondence; not Lean kernel acceptance"}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive_dir",type=Path)
    parser.add_argument("--root",type=Path)
    parser.add_argument("--receipt",type=Path)
    args = parser.parse_args()
    out = json.dumps(verify(args.archive_dir,args.root),indent=2)+"\n"
    if args.receipt:
        with args.receipt.open("x") as f:
            f.write(out)
    print(out,end="")
