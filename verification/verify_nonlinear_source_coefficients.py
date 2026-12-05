#!/usr/bin/env python3
"""Independent exact source-coefficient audit, not a Lean proof oracle.

Run from a checkout with the two original ZIP archives. No archived program
is executed. Every comparison is over QQ or ZZ, with no sampling. Structural
Lean glue is pinned to the reviewed Git blobs; a changed blob is a hard error.
Requires sympy.
"""
import argparse
import ast
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile
from sympy import QQ
from sympy.polys.rings import ring
from sympy.polys.fields import field

PIN = {
    "PhysicalSource": "9934dd77124b72a48de5ca0563696af0f1ae2899",
    "EtaEncodedData": "8537f50597a9d790e63f7baf597f2ce8ca6ea5af",
    "EtaCorrectionData": "1f4376a15560f3f06fc02807dbcf3c99f7ec809f",
    "EtaPolynomialData": "1339d85f26145283a218d0da46b34c7a093aa477",
    "EtaDivisionData": "4c08b5a63e743ad34c0c0c2253d084fa394307e3",
}
FOUR = "3291e51e191407a074c78f1258c9ceca58ae75a3d5dd1845b3d9ce725bd234d8"
NONLINEAR = "1835c65948d54fe36d6c9d8ae2d17c2b7e4f191dc4393c172e0f09c096aa4ea7"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def read_lean(root, name):
    path = root / "lean/Brent/Paper2/Nonlinear" / (name + ".lean")
    b = path.read_bytes()
    require(blob(b) == PIN[name], "reviewed Lean blob changed: " + name)
    return b.decode()

def member(z, suffix):
    matches = [n for n in z.namelist() if n.endswith("/" + suffix)]
    require(matches, "missing " + suffix)
    b = z.read(matches[0])
    require(all(z.read(n) == b for n in matches), "divergent copies: " + suffix)
    return b

def polynomial(R, entries, indices=None):
    n = R.ngens
    indices = tuple(range(n)) if indices is None else tuple(indices)
    d = {}
    for e, c in entries:
        require(len(e) == len(indices), "wrong exponent count")
        a = [0] * n
        for i, k in zip(indices, e):
            require(type(k) is int and k >= 0, "bad exponent")
            a[i] = k
        a = tuple(a)
        require(a not in d, "duplicate monomial")
        d[a] = QQ(c)
    return R.from_dict(d)

def body(src, name):
    m = re.search(r"(?ms)^def " + re.escape(name) + r"\b.*? :=\s*(.*?)(?=\n\s*\n|\Z)", src)
    require(m is not None, "missing Lean definition " + name)
    return m.group(1).strip()

def expression(src, env):
    """Interpret only the tiny arithmetic grammar used by the pinned source."""
    src = re.sub(r"\bb\.([ATsrzw])\b", r"\1", src)
    src = re.sub(r"\b(G0|G|f|W|L|k)\s+b\b", r"\1", src)
    src = src.replace("^", "**").replace("\n", " ")
    def ev(n):
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return QQ(n.value)
        if isinstance(n, ast.Name) and n.id in env:
            return env[n.id]
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return -ev(n.operand)
        if isinstance(n, ast.BinOp):
            a, b = ev(n.left), ev(n.right)
            if isinstance(n.op, ast.Add): return a + b
            if isinstance(n.op, ast.Sub): return a - b
            if isinstance(n.op, ast.Mult): return a * b
            if isinstance(n.op, ast.Div): return a / b
            if isinstance(n.op, ast.Pow):
                require(b == int(b) and b >= 0, "bad power")
                return a ** int(b)
        raise ValueError("unsupported Lean expression: " + ast.dump(n))
    return ev(ast.parse(src.strip(), mode="eval").body)

def matrix(src, name, env):
    b = body(src, name)
    m = re.search(r"!!\[(.*?)\]", b, re.S)
    require(m is not None, "missing matrix " + name)
    cells = re.split(r"[,;]", m.group(1))
    require(len(cells) == 16, "wrong matrix shape " + name)
    return [expression(x, env) for x in cells]

def sparse_blocks(b):
    lines = iter(b.decode().splitlines())
    out = []
    for line in lines:
        count = int(line)
        require(count >= 0, "negative term count")
        d = {}
        for _ in range(count):
            *e, c = map(int, next(lines).split())
            e = tuple(e)
            require(len(e) == 7 and all(k >= 0 for k in e)
                    and e not in d and c != 0, "invalid sparse block")
            d[e] = c
        out.append(d)
    return out

def coeff_fingerprint(d):
    return {"terms": len(d), "sha256": sha("".join(
        ",".join(map(str, e)) + ":" + str(c) + "\n"
        for e, c in sorted(d.items())).encode())}

def decode(src, name, n):
    m = re.search(r'^def ' + name + r' := "([^"]+)"$', src, re.M)
    require(m is not None, "missing encoded polynomial " + name)
    alpha = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
    out = []
    for term in m.group(1).split("."):
        require(len(term) > n, "truncated encoded term")
        e = tuple(alpha.index(x) for x in term[:n])
        u = 0
        for x in term[n:]:
            u = 64*u + alpha.index(x)
        c = u//2 if u % 2 == 0 else -(u//2+1)
        require(c != 0, "zero encoded term")
        out.append((e, c))
    require(len(dict(out)) == len(out), "duplicate encoded monomial")
    return out

def literal_terms(src, name, n):
    b = body(src, name + "Terms")
    pattern = r"\(!\[([0-9,\s]+)\],\s*(\(?-?\d+\)?)\)"
    pairs = [(tuple(map(int, e.split(","))), int(c.strip("()")))
             for e, c in re.findall(pattern, b)]
    require(pairs and all(len(e) == n for e, _ in pairs), "bad Lean term list")
    return pairs

def eta_check(z, encoded, polynomial_src):
    names = ["f7", "f9", "f10", "f16", "f17", "f18", "denomData"]
    decoded = {n: decode(encoded, n, 6 if n == "denomData" else 4) for n in names}
    for n in names:
        require(decoded[n] == literal_terms(polynomial_src, n, len(decoded[n][0][0])),
                "encoded/list disagreement: " + n)
    R,A,T,zv,w = ring("A,T,z,w", QQ)
    p = lambda n: R.from_dict(dict(decoded[n]))
    # Exact factors and index order in the pinned EtaCorrectionData.slot.
    f = [T-1,T+1,zv+w,zv+2,w,(A-T)*zv-2*T,(A-T)*zv+2*A,
         p("f7"),zv+1,p("f9"),p("f10"),A,(T+1)*zv+2,(T+1)*zv+2*T,
         A-T,A+T,p("f16"),p("f17"),p("f18")]
    def prod(ids):
        ans = R.one
        for i in ids: ans *= f[i]
        return ans
    d, da = prod([8,9]), prod([8,9,11])
    a0, a1 = prod([0,1,2,3,4,5,6,7]), -prod([12,2,3,13,4,14,15,7])
    aa = [a0,a1,-a1,-a0]
    bb = [-prod(x) for x in [[1,5,10,7],[12,14,16,7],[13,14,17,7],[1,6,18,7]]]
    cc = [prod(x) for x in [[1,3,2,2,5,6,6,7],[12,3,2,2,14,5,6,7],
                            [3,13,2,2,14,5,6,7],[1,3,2,2,6,5,5,7]]]
    results = []
    for i in range(4):
        blocks = sparse_blocks(member(z, "eta-original/" + str(i) + ".txt"))
        require(len(blocks) == 8, "wrong correction block count")
        for j, expected in enumerate([aa[i],bb[i],cc[i],-aa[i]]):
            actual = []
            for p0 in blocks[2*j:2*j+2]:
                require(all(e[0] == e[1] == e[6] == 0 for e in p0),
                        "unexpected correction variable")
                actual.append({e[2:6]: c for e,c in p0.items()})
            expected_pair = [dict(expected), dict(da if j == 2 else d)]
            # A simultaneous sign is the only normalization, not cancellation.
            def normalized(pair):
                require(pair[1], "zero fraction denominator")
                sign = 1 if pair[1][min(pair[1])] > 0 else -1
                return [{e: sign*c for e,c in p.items()} for p in pair]
            actual, expected_pair = normalized(actual), normalized(expected_pair)
            require(actual == expected_pair, f"correction coefficient mismatch {i},{j}")
            results.append({"slot":i,"entry":j,"numerator":coeff_fingerprint(actual[0]),
                            "denominator":coeff_fingerprint(actual[1])})
    blocks = sparse_blocks(member(z, "inputs/c195/upstream/adj_input.txt"))
    require(len(blocks) == 19 and all(e[6] == 0 for e in blocks[18]),
            "adjugate denominator layout")
    den = {e[:6]:c for e,c in blocks[18].items()}
    require(den == dict(decoded["denomData"]), "adjugate denominator differs")
    return {"encoded_polynomials":len(names),"fractions":results,
            "adjugate_denominator":coeff_fingerprint(den)}

def source_check(physical, source, graph, odd, weighted):
    R,A,T,s,r = ring("A,T,s,r", QQ)
    env = dict(A=A,T=T,s=s,r=r,k=A+T*T)
    H = [list(map(R,matrix(physical,n,env))) for n in ("H0","H1")]
    require(len(source["polynomial_T0"]) == 4, "source slice count")
    require(polynomial(R,source["den"]) == expression(body(physical,"sourceDen"),env),
            "source denominator differs")
    raw_mismatch = 0
    for h in range(4):
        require(len(source["polynomial_T0"][h]) == 64, "source matrix shape")
        for i in range(8):
            for j in range(8):
                q = R.zero
                if (i//4+j//4)%2 == h//2:
                    q = H[h%2][4*(i%4)+j%4]
                    if h >= 2:
                        q = q.compose(T,-T)*(-1 if i%4 < 3 else 1)*(-1 if j%4 == 3 else 1)*(1 if j%4 < 2 else -1)
                    if i >= 4: q = q.compose([(s,-s),(r,-r)])
                original = polynomial(R,source["polynomial_T0"][h][8*i+j])
                raw_mismatch += q != original
                # Archive vs physical polynomial gauge, independently of h.
                q *= (-1 if i in (4,5) else 1)*(-1 if j in (6,7) else 1)
                require(q == original, f"source160 mismatch {h},{i},{j}")

    R,A,T,s,r,z,y = ring("A,T,s,r,z,y", QQ)
    ps = lambda x: polynomial(R,x,(0,1,2,3))
    pg = lambda x: polynomial(R,x,(0,1,4,5))
    pf = lambda x: polynomial(R,x)
    den = pf(graph["target_denominator"])
    require(den == ps(source["den"]), "graph source denominator differs")
    require(graph["integer_source_scale"] == 1, "unexpected integer source scale")
    require(len(graph["entries"]) == len(graph["graph_scaled_entries"]) == 16,
            "graph entries shape")
    require(len(graph["column_scales"]) == 4, "column scale count")
    for i,(n,d) in enumerate(graph["entries"]):
        require(pg(d) != 0 and pg(n)*pg(graph["column_scales"][i//4])
                == pg(d)*pg(graph["graph_scaled_entries"][i]), f"column scale {i}")
    for h in range(4):
        for key in ("H","E","M"):
            require(len(graph[key])==4 and len(graph[key][h])==64, "graph matrix shape")
        for i in range(8):
            for j in range(8):
                idx = 8*i+j
                H0 = ps(source["polynomial_T0"][h][idx])*pg(graph["column_scales"][j%4])
                E0 = pg(graph["graph_scaled_entries"][4*(j%4)+h])*den if j==(i+4*(h//2))%8 else R.zero
                require(pf(graph["H"][h][idx])==H0, f"graph H {h},{i},{j}")
                require(pf(graph["E"][h][idx])==E0, f"graph E {h},{i},{j}")
                require(pf(graph["M"][h][idx])==H0-E0, f"graph M {h},{i},{j}")

    F,A,T,z,w = field("A,T,z,w", QQ)
    env = dict(A=A,T=T,z=z,w=w,k=A+T*T)
    for n in ("G0","G","f","W","L"):
        env[n] = expression(body(physical,n),env)
    E = list(map(F,matrix(physical,"Eraw",env)))
    p = lambda x: F(polynomial(F.ring,x))
    y = (w+z)*(A+T)**2/(4*A*T)
    def graph_p(entries):
        ans = F.zero
        for (a,b,c,d),v in entries:
            ans += QQ(v)*A**a*T**b*z**c*y**d
        return ans
    for h in range(4):
        for j in range(4):
            n,d=odd["entries"][h][j]
            require(p(d)!=0 and E[4*h+j]*p(d)==p(n), f"odd graph fraction {h},{j}")
            n,d=graph["entries"][4*j+h]
            require(graph_p(d)!=0 and E[4*h+j]*graph_p(d)==graph_p(n),
                    f"graph variable change {h},{j}")
    n,d = weighted["c"]
    cg = expression(body(physical,"cg"),env)
    require(p(d)!=0 and cg*p(d)==p(n), "weighted skew scalar c_g")
    return {"source_entries":256,"raw_sign_mismatches_before_transport":raw_mismatch,
            "negative_polynomial_rows":[4,5],"negative_polynomial_columns":[6,7],
            "source_denominator":True,"graph_target_denominator":True,
            "column_scaled_fractions":16,"graph_H_entries":256,
            "graph_E_entries":256,"graph_M_entries":256,
            "odd_graph_fractions":16,"graph_coordinate_fractions":16,
            "weighted_cg_fraction":True}

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1])
    a.add_argument("--four-slot",type=Path,required=True)
    a.add_argument("--nonlinear",type=Path,required=True)
    a.add_argument("--receipt",type=Path)
    args=a.parse_args()
    require(sha(args.four_slot.read_bytes())==FOUR,"four-slot archive SHA256")
    require(sha(args.nonlinear.read_bytes())==NONLINEAR,"nonlinear archive SHA256")
    lean={n:read_lean(args.root,n) for n in PIN}
    with ZipFile(args.four_slot) as z, ZipFile(args.nonlinear) as w:
        data={n:member(z,n) for n in ("source160.json","graph162.json","weighted-skew189.json")}
        for n,b in data.items():
            require(member(w,n)==b,"archive copies differ: "+n)
        data["odd-graph-factors.json"]=member(w,"odd-graph-factors.json")
        result={"archive_sha256":[FOUR,NONLINEAR],"lean_git_blobs":PIN,
                "members":{n:sha(b) for n,b in data.items()},
                "source":source_check(lean["PhysicalSource"],
                    *[json.loads(data[n]) for n in ("source160.json","graph162.json",
                    "odd-graph-factors.json","weighted-skew189.json")]),
                "eta":eta_check(z,lean["EtaEncodedData"],lean["EtaPolynomialData"]),
                "scope":"independent arithmetic provenance, not kernel acceptance"}
    output=json.dumps(result,indent=2)+"\n"
    if args.receipt:
        with args.receipt.open("x") as f: f.write(output)
    print(output,end="")

if __name__=="__main__":
    main()
