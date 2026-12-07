#!/usr/bin/env python3
"""Exact independent replay for RATIONAL_FAMILIES's actual source-bound surface tables.

The Lean source tables are parsed as integer literals and compared to the
published arrays before testing any identity. No floating-point arithmetic,
numerical rank, or finite-field substitution is used here.
"""
import ast
import json
import re
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean/Brent/Paper2/Early/RationalFamilies"
DATA = ROOT / "verification"
NAMES = ["rational12.json", "rational-chart2.json", "rational-chart3.json",
         "rational-chart4.json"]
GROUPS = [[4, 17, 34, 40], [9, 25, 28, 35],
          [12, 19, 22, 32], [15, 38, 44, 48]]
SUPPORTS = [sum((GROUPS[i] for i in g), []) for g in
            [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]]
DEGREES = [6, 15, 39, 33, 15]
# det of integer polynomial matrix numerator, not of the rational map.
DETERMINANTS = [[(2**108, 4), (2**20, 12)],
                [(2**144, 16), (1, 0)],
                [(2**104, 8), (2**20, 12)],
                [(2**108, 4), (1, 0)]]

def require(test, message):
    if not test:
        raise ValueError(message)

def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def add(a, b):
    out = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return trim(out)

def scale(a, q):
    return trim([q*x for x in a])

def mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i+j] += x*y
    return trim(out)

def ev(p, t):
    out = 0
    for c in reversed(p):
        out = out*t+c
    return out

def rows(src, mode):
    start = src.index("def " + mode + "Rows")
    block = src[start:]
    a = block.index("![") + 1
    b = block.index("\n]", a) + 2
    literal = block[a:b]
    # The larger charts use separately elaborated, private literal rows.
    # Only the exact canonical sixteen identifiers are accepted; each
    # definition is still parsed as an integer literal, never evaluated.
    names = [x.strip() for x in literal[1:-1].split(",")]
    if names == [f"{mode}Row{i}" for i in range(16)]:
        result = []
        for name in names:
            matches = re.findall(
                rf"^private def {re.escape(name)} : List Coeffs := (\[.*\])$",
                src, flags=re.MULTILINE)
            require(len(matches) == 1, "unique split row: " + name)
            result.append(ast.literal_eval(matches[0]))
        return result
    return ast.literal_eval(literal)

def den(src, name):
    return ast.literal_eval(re.search(r"den := (\[[^\]]*\])",
                                    src[src.index("def " + name):]).group(1))

def family(name):
    src = (SOURCE / (name+"Data.lean")).read_text()
    fs = [rows(src,m) for m in "uvw"]
    d = den(src,"family")
    require(all(len(r)==16 and all(len(v)==48 for v in r) for r in fs),
            name+" shape")
    a = [[trim(fs[m][i][s]) for m in range(3) for i in range(16)]
         for s in range(48)]
    return d,a

def target(a,b,c):
    return a%4 == b//4 and a//4 == c//4 and b%4 == c%4

def tensor_coeffs(p,a,b,c):
    out = []
    for s in p:
        out = add(out,mul(mul(s[a],s[16+b]),s[32+c]))
    return out

def check_identity(d,p,bound):
    require(3*max([len(d)-1]+[len(c)-1 for s in p for c in s]) == bound,
            "degree bound")
    expected = mul(mul(d,d),d)
    for a in range(16):
        for b in range(16):
            for c in range(16):
                require(tensor_coeffs(p,a,b,c)==(expected if target(a,b,c) else []),
                        f"Brent coefficient {a,b,c}")

def determinant(matrix):
    a = [r[:] for r in matrix]
    prev, sign = 1, 1
    for k in range(len(a)-1):
        p = next((i for i in range(k,len(a)) if a[i][k]),None)
        if p is None:
            return 0
        if p != k:
            a[p],a[k] = a[k],a[p]
            sign = -sign
        v = a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                x = a[i][j]*v-a[i][k]*a[k][j]
                q,r = divmod(x,prev)
                require(r==0,"non-exact Bareiss division")
                a[i][j] = q
        for i in range(k+1,len(a)):
            a[i][k] = 0
        prev = v
    return sign*a[-1][-1]

def map_data(chart):
    src = (SOURCE / f"Surface{chart}Data.lean").read_text()
    return [([1],[[[1] if a==b else [] for b in range(16)] for a in range(16)])] + [
        (den(src,m+"Map"),rows(src,m)) for m in "vw"]

def weights(chart,s,mode):
    if mode==0:
        return [1],[1]
    if chart==2 and s in GROUPS[0]:
        return ([0,1],[2]) if mode==1 else ([2],[0,1])
    if chart==3 and s in GROUPS[3]:
        return ([2],[0,1]) if mode==1 else ([0,1],[2])
    return [1],[1]

def main():
    raw = np.load(DATA/"lwh-laurent.npy",allow_pickle=False)
    require(raw.shape==(3,48,3,16),"Laurent shape")
    d,p = family("Lwh")
    expected = [[trim(int(raw[k,s,m,a]) for k in range(3))
                 for m in range(3) for a in range(16)] for s in range(48)]
    require(d==[0,8] and p==expected,"LWH Lean table provenance")
    check_identity(d,p,DEGREES[0])
    base = [[ev(a,2) for a in s] for s in p]
    print(json.dumps({"family":"Lwh","coordinates":4096,"bound":6}))
    for chart,filename in enumerate(NAMES,1):
        data = json.loads((DATA/filename).read_text())
        support = SUPPORTS[chart-1]
        require(data["support_1based"]==support and data["factor_scale"]==16,
                "support metadata")
        rawden = [int(x) for x in data["denominator"]]
        expected = [[scale(rawden,x) for x in s] for s in base]
        for i,s in enumerate(support):
            expected[s-1] = [trim(map(int,x)) for x in data["numerators"][48*i:48*(i+1)]]
        dc,q = family(f"Chart{chart}")
        require(dc==scale(rawden,16) and q==expected,"chart Lean table provenance")
        check_identity(dc,q,DEGREES[chart])
        require(dc[0] != 0,"chart anchor pole")
        for s in range(48):
            for k in range(48):
                require(ev(q[s][k],0)*16==base[s][k]*dc[0],"h=0 anchor")
        maps = map_data(chart)
        det_records = []
        for m,(dm,M) in enumerate(maps):
            require(len(M)==16 and all(len(r)==16 for r in M),"map shape")
            require(sum(x!=0 for x in dm)==1,"map denominator not Laurent unit")
            if m:
                coefficient,exponent=DETERMINANTS[chart-1][m-1]
                degree=16*max(len(v)-1 for row in M for v in row)
                require(exponent<=degree,"determinant degree")
                for x in range(degree+1):
                    actual=determinant([[ev(v,x) for v in row] for row in M])
                    require(actual==coefficient*x**exponent,"map determinant")
                det_records.append({"mode":m,"bound":degree,"nodes":degree+1,
                                    "coefficient":str(coefficient),"exponent":exponent})
            for s in support:
                wn,wd=weights(chart,s,m)
                for a in range(16):
                    value=[]
                    for i in range(16):
                        value=add(value,scale(M[a][i],base[s-1][16*m+i]))
                    lhs=mul(mul(wn,d),value)
                    rhs=mul(mul(wd,dm),scale(p[s-1][16*m+a],16))
                    require(lhs==rhs,"actual normalized transport")
        # The identity of partial sums at h and 0 follows from the exact
        # Brent identities and the fixed complementary factors. Applying
        # three linear maps preserves equality of these partial tensors.
        # The checked normalized anchor then identifies the result at t.
        print(json.dumps({"chart":chart,"coefficients":4096,
                          "bound":DEGREES[chart],"anchor_coordinates":2304,
                          "transport_coordinates":576,"determinants":det_records}))

if __name__ == "__main__":
    main()
