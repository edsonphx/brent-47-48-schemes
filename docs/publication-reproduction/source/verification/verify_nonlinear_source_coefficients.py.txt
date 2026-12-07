#!/usr/bin/env python3
"""Independent exact source-coefficient audit, not a Lean proof oracle.

Run from a checkout with the two original ZIP archives, optionally the original
relative-anchor and residual ZIPs. No archived program is executed. Polynomial
identities are over QQ or ZZ; the published rank witness is over F_3943. Structural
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


# The residual archive uses the same physical anchor as the actual-anchor
# archive. Authenticate both, then independently solve the original normal
# and reconstruct the full nine-group coefficient matrix. No archived
# executable, stored solution (apart from four free coordinates), or Lean
# witness table is used to solve the system.
RESIDUAL = "a10b2249409ca41237fc181078aafb46620928aee2d4492ec8c391a27da202f9"
ANCHOR = "671eda94983d5fb0743337c570ed269f556c6c65cd2f5888e1a7457b548f8764"
RESIDUAL_PINS = {
    "ActualAnchorCyclicData": "409556b31bec650ef2c456ad3e4b06f23ab9e82e",
    "ActualAnchorJacobianData": "2ff2d085c399913bb5d2b4baf59bb75bb9d4b456",
    "ActualAnchorPhysicalMinorPackedRows": "ce3caeaf0d384aeb0675158fcae5dc5eb7107a34",
    "ActualAnchorSchurData": "04852644db088a407047f47f54b4fa470a80cffc",
    "ActualAnchorSchurComplement": "f871919dff114ac631c0d0df3382a63e5ec75e88",
    "ActualAnchorInputData": "1937d87a00a75b245b2d8e6e9ea797ff5dce2e00",
    "ActualAnchorCoefficient": "be95fde909a85d33af521d0eac6c7116b74cab35",
    "ActualAnchorRank84Witness": "711f75bc0fcc4867c5aa5c9887c1a72d37d84809",
    "ActualAnchorResidualColumnData": "82621aac140e4e273b38d880487099d80e79d00d",
    "RationalNormalData": "af88302ceee563508155cbc168ca80efd236b658",
    "RationalNormal": "c9ce9599502bda74edfa5766d269feb90daff4fd",
    "RationalAnchorGroupData": "06dc3579672820eebd45e5963dde57edab3a6e63",
    "ActualAnchorRank84": "e83d5c7257619e150a4b38cd57bab007db9ebd7f",
    "RationalAnchorPowerReduction": "72068ac243e3c573154227e84ec3950494250951",
    "RationalAnchorGroupReduction": "104e11f0249afc09695aef8daa0c482ce420acda"
}

def residual_lean(root):
    out = {}
    for name, expected in RESIDUAL_PINS.items():
        data = (root / "lean/Brent/Paper2/Residual" / (name + ".lean")).read_bytes()
        require(blob(data) == expected, "reviewed residual source changed: " + name)
        out[name] = data.decode()
    return out

def array_literal(src, name):
    # Read exactly one complete bracketed Lean literal, including nested
    # arrays. Never silently ignore subsequent entries or interpret code.
    pattern = r"(?m)^(?:private )?def " + re.escape(name) + r"\s*:[^\n]*?:=\s*[#!]?\["
    matches = list(re.finditer(pattern, src))
    require(len(matches) == 1, "missing/duplicate array: " + name)
    start = matches[0].end() - 1
    depth = 0
    for end in range(start, len(src)):
        c = src[end]
        if c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0:
                data = src[start:end+1].replace("#[", "[").replace("![", "[")
                require(re.fullmatch(r"[\[\],\s\d-]+", data), "nonliteral array: " + name)
                return ast.literal_eval(data)
    raise ValueError("unterminated array: " + name)

def residual_source_check(root, residual, anchor):
    import io
    import numpy as np
    import sys
    from fractions import Fraction as F
    from itertools import product
    from sympy import Matrix

    # The authenticated original contains exact large rational numerators.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    require(sha(residual.read_bytes()) == RESIDUAL, "residual archive SHA256")
    require(sha(anchor.read_bytes()) == ANCHOR, "actual-anchor archive SHA256")
    lean = residual_lean(root)
    L = lean["ActualAnchorInputData"]
    N = lean["RationalNormal"]
    ND = lean["RationalNormalData"]
    p = 3943
    checked_members = {}
    with ZipFile(residual) as z, ZipFile(anchor) as a:
        def get(archive, path):
            require(archive.namelist().count(path) == 1, "missing/duplicate " + path)
            b = archive.read(path)
            checked_members[path] = sha(b)
            return b
        pre = "spectral/reference_groups/"
        def common(path):
            b = get(a, pre + path)
            require(b == get(z, "DPS48_residual_closure_audit/" + pre + path),
                    "relative/residual archive disagreement: " + path)
            return b
        raw_source = json.loads(common("inputs/small_sources.json"))[2]
        raw_chart = common("inputs/donor-anchor-3943-2.npz")
        raw_stack = common("rank_stack.npz")
        raw_vel = common("moving_exact_input.txt")
        reflected = json.loads(common("reflection.json"))
        raw_normal = get(a, "spectral/normal_solution.txt")
        frame = json.loads(get(a, "spectral/frame_replay_receipt.json"))["Wprime"]
        frame_graph = json.loads(get(a, pre + "generic/graph.json"))
        boundary = get(a, pre+"boundary.py").decode()

    def qarr(x):
        return np.vectorize(lambda v:F(str(v)), otypes=[object])(np.asarray(x, dtype=object))
    def mod(x):
        def one(v):
            v = F(v)
            require(v.denominator % p != 0, "bad reduction denominator")
            return (v.numerator % p)*pow(v.denominator % p, -1, p)%p
        return np.vectorize(one, otypes=[np.int64])(np.asarray(x,dtype=object))
    def eq(a,b,msg):
        require(np.array_equal(a,b), msg)
    def qinv(A):
        require(A.ndim == 2 and A.shape[0] == A.shape[1], "inverse shape")
        return qarr(Matrix(A.tolist()).inv(method="DM").tolist())
    def mm(A,B):
        # All operands reduced to [0,p); the largest contracted dimension
        # below is 84, so signed int64 cannot overflow.
        return (A@B)%p
    def minv(A):
        require(A.ndim == 2 and A.shape[0] == A.shape[1], "modular inverse shape")
        n = len(A)
        B = np.column_stack((A.copy()%p, np.eye(n,dtype=np.int64)))
        for j in range(n):
            nz = np.flatnonzero(B[j:,j])
            require(len(nz)>0, "singular modular pivot")
            i = j+int(nz[0])
            B[[j,i]] = B[[i,j]]
            B[j] = B[j]*pow(int(B[j,j]),-1,p)%p
            c = B[:,j].copy()
            c[j] = 0
            B = (B-c[:,None]*B[j])%p
        return B[:,n:]
    def echelon(A):
        B = A.copy()%p
        rows, cols = list(range(len(B))), []
        k = 0
        for j in range(B.shape[1]):
            nz = np.flatnonzero(B[k:,j])
            if not len(nz):
                continue
            i = k+int(nz[0])
            B[[k,i]] = B[[i,k]]
            rows[k],rows[i] = rows[i],rows[k]
            B[k] = B[k]*pow(int(B[k,j]),-1,p)%p
            B[k+1:] = (B[k+1:]-B[k+1:,j,None]*B[k])%p
            cols.append(j)
            k += 1
            if k == len(B):
                break
        return rows[:k],cols

    idx = [[(i,j) for i,j in product(range(8),repeat=2)
            if (i//4+j//4)%2 == e] for e in (0,1)]
    parity = lambda k:k//2%2
    def pack(A,e):
        return np.asarray([A[i,j] for i,j in idx[e]],dtype=A.dtype)
    def unpack(v,e,dtype=object):
        A = np.zeros((8,8),dtype=dtype)
        for (i,j),x in zip(idx[e],v,strict=True):
            A[i,j] = x
        return A

    # Rational anchor and fixed shear, all 1024 entries including zeros.
    require(raw_source["base"] == [3,5,2,3,2,-1] and raw_source["u"] == "1",
            "wrong physical source mark")
    T = qarr(raw_source["T"])
    require(T.shape == (2,8,8,8), "source tensor shape")
    T[:,6] += 3*T[:,7]
    TM = mod(T)
    packedT = array_literal(L,"packedT")
    require(np.shape(packedT) == (2,8,32), "Lean anchor shape")
    for g,k in product(range(2),range(8)):
        eq(TM[g,k],unpack(packedT[g][k],parity(k),np.int64),
           f"original anchor mismatch {g},{k}")

    with np.load(io.BytesIO(raw_chart),allow_pickle=False) as c:
        require(int(c["prime"]) == p and int(c["source_index"]) == 2,"wrong anchor index")
        keep,omit = c["keep"].tolist(),c["omit"].tolist()
    require(len(keep)==172 and len(omit)==84 and sorted(keep+omit)==list(range(256)),
            "anchor coordinate partition")
    eq(keep,array_literal(L,"selected"),"selected coordinate mismatch")
    eq(omit,array_literal(L,"omitted"),"omitted coordinate mismatch")

    # Recover the exact eight cyclic power slices of each aggregate, and
    # solve all 16 four-coordinate expansions directly from the source.
    bases, gen, rinv, coef = [],[],[],[]
    for g in range(2):
        ri = qinv(T[g,4])
        G = T[g,6]@ri
        B = [T[g,4]]
        for _ in range(7):
            B.append(G@B[-1])
        coeff = []
        for k in range(8):
            e = parity(k)
            A = np.column_stack([pack(B[2*j+e],e) for j in range(4)])
            rows,cols = echelon(mod(A))
            require(cols == list(range(4)), "cyclic rank")
            w = qinv(A[rows])@pack(T[g,k],e)[rows]
            eq(A@w,pack(T[g,k],e),"rational cyclic coefficient mismatch")
            coeff.append(w)
        bases.append(B)
        gen.append(G)
        rinv.append(ri)
        coef.append(coeff)

    # The original coordinate gauge retains the first eight equations
    # in each parity block, as in RationalNormalData.correction.
    pairs = [np.column_stack([pack(bases[g][2*j+e],e)
                             for g in range(2) for j in range(4)]) for e in (0,1)]
    pinv = [qinv(A[:8]) for A in pairs]
    retained = [0,1,2,3,5,7]
    def lift(v):
        dR,dU = unpack(v[:32],0),unpack(v[32:],1)
        ds = []
        for g in range(2):
            sign = 1 if g==0 else -1
            dG = sign*(dU-gen[g]@dR)@rinv[g]
            b = [sign*dR]
            for k in range(1,8):
                b.append(dG@bases[g][k-1]+gen[g]@b[-1])
            ds.append([sum((coef[g][k][j]*b[2*j+parity(k)] for j in range(4)),
                           np.zeros((8,8),dtype=object)) for k in range(8)])
        residuals = []
        for k in retained:
            e = parity(k)
            d = pack(ds[0][k]+ds[1][k],e)
            w = -(pinv[e]@d[:8])
            for g in range(2):
                ds[g][k] += sum((w[4*g+j]*bases[g][2*j+e] for j in range(4)),
                                np.zeros((8,8),dtype=object))
            residuals.extend((d+pairs[e]@w)[8:])
        return np.asarray(ds,dtype=object),np.asarray(residuals,dtype=object)

    original_normal = qarr(raw_normal.decode().split())
    require(original_normal.shape==(64,), "original normal inventory")
    nr = array_literal(ND,"normalRows")
    require(len(nr)==len(set(nr))==60 and all(0<=i<144 for i in nr),"normal rows")
    # Use only the prescribed four free rational coordinates as input;
    # the first sixty original coordinates are comparison targets.
    free = original_normal[60:].copy()
    J = np.column_stack([lift(v)[1] for v in np.eye(64,dtype=object)])
    require(J.shape==(144,64),"normal Jacobian shape")
    v = np.concatenate((qinv(J[nr,:60])@(-J[nr,60:]@free),free))
    eq(v,original_normal,"independent rational normal regeneration")
    normal,res = lift(v)
    require(not any(res) and not (normal[0]+normal[1]).any(),
            "normal does not annihilate every actual derivative")
    eq(mod(v),array_literal(N,"normalResidues"),"Lean normal residues")
    eq(mod(free),array_literal(ND,"freeValues"),"Lean normal free-coordinate gauge")

    # Exact moving-reference derivative; the archive's raw normal is not
    # assumed equal over Q to Lean's intentionally different rational lift.
    def rational_matrix(src,name):
        m = re.search(r"(?m)^def "+re.escape(name)+r"\b[^\n]*:=\s*!!\[(.*?)\]",src,re.S)
        require(m is not None,"missing rational matrix: "+name)
        return qarr([[x.strip() for x in row.split(",")] for row in m.group(1).split(";")])
    # Regenerate the moving frame from the graph and the exact total.
    # The stored frame is only a comparison target.
    import math
    import sympy as sp
    from itertools import combinations
    A,Tpar,z,y = sp.symbols("A T z y")
    symbols = (A,Tpar,z,y)
    point = (F(3),F(5),F(-6),F(-5,2))
    subs = dict(zip(symbols,point,strict=True))
    q=(A+Tpar)**2
    K=(A+1)*(A+Tpar*Tpar)
    f=((Tpar+1)*z+2*Tpar)*((Tpar+1)*z+2)
    g1=q*q*z*f-4*Tpar*K*q*z*y*(z+2)
    g0=4*Tpar*K*q*z*y*(z+2)-16*A*Tpar*Tpar*K*y*y*(z+2)
    c=-g0/g1
    cz,cy=(F(str(sp.diff(c,x).subs(subs))) for x in (z,y))
    require(cz and cy and -cz/cy==F(3995,10563),"original graph direction")
    dy=-cz/cy
    def dual(poly,k):
        value=sum(F(v)*math.prod(x**e for x,e in zip(point,exps,strict=True))
                  for exps,v in poly)
        derivative=sum(F(v)*exps[k]*math.prod(
            x**(e-int(i==k)) for i,(x,e) in enumerate(zip(point,exps,strict=True)))
            for exps,v in poly if exps[k])
        return value,derivative
    def graph_derivative(i,h,k):
        n,d=frame_graph["entries"][4*i+h]
        nv,nd=dual(n,k)
        dv,dd=dual(d,k)
        require(dv != 0,"graph denominator at frame mark")
        return nv/dv,(nd*dv-nv*dd)/(dv*dv)
    require(len(frame_graph["entries"])==16,"graph frame inventory")
    EE=np.zeros((4,8,8),dtype=object)
    dE=EE.copy()
    for i,h in product(range(4),repeat=2):
        v,dz=graph_derivative(i,h,2)
        v2,ddy=graph_derivative(i,h,3)
        require(v==v2,"graph derivative point disagreement")
        dv=dz+dy*ddy
        if h>=2 and i>=2:
            v,dv=-v,-dv
        for g in range(2):
            EE[h,4*g+i,4*(g^(h//2))+i]=v
            dE[h,4*g+i,4*(g^(h//2))+i]=dv
    Fprime=np.zeros((4,8),dtype=object)
    for e in (0,1):
        O=T.sum(0)[4+2*e:6+2*e].reshape(2,64)
        d=dE[2*e:2*e+2].reshape(2,64)
        columns=next(([i,j] for i,j in combinations(range(64),2)
                      if O[0,i]*O[1,j]-O[1,i]*O[0,j]),None)
        require(columns is not None,"graph plane rank")
        coeffs=d[:,columns]@qinv(O[:,columns])
        eq(coeffs@O,d,"full graph derivative")
        Fprime[2*e:2*e+2,4+2*e:6+2*e]=-coeffs
    eq(Fprime,qarr(frame),"regenerated original frame derivative")
    require(Fprime.shape==(4,8),"moving frame shape")
    eq(Fprime,rational_matrix(N,"frameDerivative"),"Lean exact frame derivative")
    vel = np.stack([normal[0,:4],normal[0,:4]+np.tensordot(Fprime,T[0],axes=1)])
    lines = raw_vel.decode().splitlines()
    require(len(lines)==16,"moving reference input inventory")
    original_vel = qarr([[lines[i+j].split() for j in range(4)] for i in (7,12)]).reshape(2,4,8,8)
    eq(vel,original_vel,"independent exact moving velocities")
    VM = mod(vel)
    packedV = array_literal(L,"packedVelocity")
    for g,k in product(range(2),range(4)):
        eq(VM[g,k],unpack(packedV[g][k],parity(k),np.int64),
           f"Lean moving velocity residue {g},{k}")

    # Read the two original 2x2 boundary frame literals by AST only.
    # No archived code is imported or executed.
    parsed = ast.parse(boundary)
    def boundary_block(name):
        matches = [node.value for node in parsed.body
                   if isinstance(node,ast.Assign)
                   and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)
                   and node.targets[0].id==name]
        require(len(matches)==1 and isinstance(matches[0],ast.Call),
                "boundary frame literal "+name)
        def cell(node):
            require(isinstance(node,ast.Call) and isinstance(node.func,ast.Name)
                    and node.func.id=="Q" and len(node.args)==2 and not node.keywords,
                    "boundary fraction grammar")
            return F(*(ast.literal_eval(x) for x in node.args))
        return np.asarray([[cell(x) for x in row.elts]
                           for row in matches[0].args[0].elts],dtype=object)
    E = np.zeros((4,8),dtype=object)
    E[:2,4:6] = boundary_block("ve")
    E[2:,6:8] = boundary_block("vo")@np.asarray([[1,-3],[0,1]],dtype=object)
    eq(EE,np.tensordot(E,T.sum(0),axes=1),"original graph frame identity")
    I = np.eye(8,dtype=np.int64)
    Wh = (I[:4]+mod(E))%p
    Wh[0] = (Wh[0]+Wh[1])%p
    W = [I[4:],I[:4],I[:4],Wh,mod(qarr(reflected))]
    for mode,k in product((1,2),(0,1)):
        w = np.zeros((4,8),dtype=np.int64)
        w[0,2*k:2*k+2]=[1,p-1]
        w[1,2*k+1]=w[2,4+2*k]=w[3,5+2*k]=1
        W.append(w)
    eq(W,array_literal(L,"packedW"),"all nine original Lean frame residues")


    # Reconstruct the intrinsic 176-column physical Jacobian from the
    # independently recovered cyclic bases, not the differently
    # parameterized B/C/A Jacobian stored in donor-anchor-3943-2.npz.
    # The first 172 columns are the actual Lean selected minor.
    def detmod(A):
        A=A.copy()%p
        determinant=1
        for j in range(len(A)):
            nz=np.flatnonzero(A[j:,j])
            if not len(nz):
                return 0
            i=j+int(nz[0])
            if i!=j:
                A[[i,j]]=A[[j,i]]
                determinant=-determinant
            v=int(A[j,j])
            determinant=determinant*v%p
            A[j]=A[j]*pow(v,-1,p)%p
            A[j+1:]=(A[j+1:]-A[j+1:,j,None]*A[j])%p
        return determinant%p
    coefficient_literals=re.findall(r"!!\[([^\]]+)\]",lean["ActualAnchorCyclicData"])
    require(len(coefficient_literals)==2,"cyclic coefficient literal inventory")
    for g in range(2):
        stored=np.array([[int(x.strip()) for x in row.split(",")]
                         for row in coefficient_literals[g].split(";")],dtype=np.int64)
        eq(mod(coef[g]),stored,"Lean cyclic coefficient binding")
    physical_cols=[]
    for g in range(2):
        B=mod(bases[g])
        G=mod(gen[g])
        cs=mod(coef[g])
        for j in range(88):
            dT=np.zeros((8,8,8),dtype=np.int64)
            if j<64:
                dR=np.zeros((8,8),dtype=np.int64)
                dG=dR.copy()
                (dR if j<32 else dG)[idx[j//32][j%32]]=1
                dB=[dR]
                for k in range(1,8):
                    dB.append((mm(dG,B[k-1])+mm(G,dB[-1]))%p)
                for k in range(8):
                    dT[k]=sum((cs[k,l]*dB[2*l+parity(k)] for l in range(4)),
                              np.zeros((8,8),dtype=np.int64))%p
            else:
                k=retained[(j-64)//4]
                dT[k]=B[2*((j-64)%4)+parity(k)]
            physical_cols.append(np.concatenate([pack(dT[k],parity(k)) for k in range(8)]))
    physical_J=np.asarray(physical_cols).T
    require(physical_J.shape==(256,176),"physical Jacobian inventory")
    physical_minor=physical_J[keep,:172]
    packed=lean["ActualAnchorPhysicalMinorPackedRows"]
    def unpack_rows(name,width):
        rows=array_literal(packed,name)
        require(len(rows)==width and all(0<=x<1<<(12*width) for x in rows),
                "physical packed rows "+name)
        return np.array([[(x>>(12*j))&4095 for j in range(width)] for x in rows],
                        dtype=np.int64)
    eq(physical_minor,unpack_rows("minorRows",172),"all original physical minor entries")
    eq(minv(physical_minor),unpack_rows("inverseRows",172),"regenerated physical inverse")
    require(detmod(physical_minor)==2776,"literal physical pivot determinant")
    flat=TM[0].reshape(8,64)
    rows=array_literal(lean["ActualAnchorSchurData"],"schurRows")
    cols=array_literal(lean["ActualAnchorSchurData"],"schurCols")
    P=flat[np.ix_(rows,cols)]
    require(detmod(P)==1629,"literal Schur pivot")
    Pi=minv(P)
    dflat=np.zeros((8,8,8),dtype=np.int64)
    dflat[:4]=VM[0]
    dflat=dflat.reshape(8,64)
    schur=(dflat-mm(mm(dflat[:,cols],Pi),flat[rows])
           -mm(mm(flat[:,cols],Pi),dflat[rows])
           +mm(mm(mm(mm(flat[:,cols],Pi),dflat[np.ix_(rows,cols)]),Pi),flat[rows]))%p
    require(int(schur[0,2])==2831,"literal intrinsic normal derivative")

    # Rebuild the nine complete 64 x 84 Schur residual coefficient maps
    # directly from the authenticated rational source and solved normal.
    sr = array_literal(L,"spectralRows")
    sc = list(range(46))
    require(len(sr)==len(set(sr))==46 and all(0<=i<64 for i in sr),"spectral pivot inventory")
    Es = np.zeros((84,8,8,8),dtype=np.int64)
    for e,n in enumerate(omit):
        k,j = divmod(n,32)
        Es[e,k][idx[parity(k)][j]]=1
    d0 = np.zeros((8,8,8),dtype=np.int64)
    d0[:4] = VM[0]
    comm = lambda a,b:(mm(a,b)-mm(b,a))%p
    def entry(a,b):
        return np.r_[pack(a,1),pack(b,0)]
    archive_Q,lean_Q = [],[]
    hrows = array_literal(lean["ActualAnchorResidualColumnData"],"columnMatrixRows")
    wit = lean["ActualAnchorRank84Witness"]
    for g,w in enumerate(W):
        mode = 0 if g<5 else 1 if g<7 else 2
        moving = g in (1,2)
        raw = TM if not mode else TM.transpose(0,mode+1,4-mode,1)
        errors = Es if not mode else Es.transpose(0,mode+1,4-mode,1)
        Tg = np.einsum("ij,gjkl->gikl",w,raw)%p
        U0 = Tg[0].copy()
        if mode:
            require(not U0[:,:,:4].any(),"alternate receiver mark")
            U0[:,:,:4] = (np.tensordot(w,d0.transpose(mode,3-mode,0),axes=1)%p)[:,:,:4]
        elif moving:
            U0 = VM[g-1]
        Y = Tg.sum(0)%p
        Yi = minv(Y[0])
        a,b,c = [mm(x,Yi) for x in Y[1:]]
        R = mm(U0,minv(U0[0]))
        S = mm(Tg[1],minv(Tg[1,0]))
        B = (R-S)%p
        Bi = minv(B[2])
        X,Z = mm(B[1],Bi),mm(B[3],Bi)
        U = mm(U0[0] if moving else Tg[0,0],Yi)
        V = I if moving else (I-U)%p
        C = mm(B[2],(mm(mm(V,R[2]),U)-mm(mm(U,S[2]),V))%p)
        D = mm(mm(B[2],R[2] if moving else (mm(V,R[2])+mm(U,S[2]))%p),Bi)
        Ci = minv(C)
        cols = []
        for e in (1,0):
            for i,j in idx[e]:
                unit = np.zeros_like(I)
                unit[i,j] = 1
                dx,dz = (unit,0*I) if e else (0*I,unit)
                cols.append(entry((comm(dx,Z)+comm(X,dz))%p,
                    (comm(a,dz)+comm(dx,c)+mm(mm(dz,b),X)+mm(mm(Z,b),dx)
                     -mm(mm(dx,b),Z)-mm(mm(X,b),dz))%p))
        Jf = np.asarray(cols).T
        rr,cc = echelon(Jf)
        require(len(cc)==46,"spectral rank "+str(g))
        H = []
        for err in errors:
            eg = np.tensordot(w,err,axes=1)%p
            u,vv,ww = [mm((eg[j]-mm(aj,eg[0]))%p,Yi)
                       for j,aj in zip(range(1,4),(a,b,c))]
            L1 = (comm(u,c)+comm(a,ww)-mm(X,(comm(vv,c)+comm(b,ww))%p)
                  +mm(Z,(comm(vv,a)+comm(b,u))%p))%p
            K = -mm(L1,Ci)%p
            L2 = (comm(u,Z)+comm(X,ww)+mm(mm(Z,vv),X)-mm(mm(X,vv),Z))%p
            H.append(entry(K,(-mm(K,D)-(0*L2 if moving else L2))%p))
        H = np.asarray(H).T
        require(H.shape==(64,84),"coefficient matrix shape")
        rows = hrows[g]
        require(len(rows)==64 and all(0<=n<1<<(12*84) for n in rows),"packed H shape")
        eq(H,[[(n>>(12*j))&4095 for j in range(84)] for n in rows],
           "all original H coefficients vs Lean, group "+str(g))
        P = Jf[np.ix_(sr,sc)]
        Pi = minv(P)
        eq(P,array_literal(wit,"pivotRows"+str(g)),"Lean spectral pivot "+str(g))
        eq(Pi,array_literal(wit,"pivotLeftRows"+str(g)),"Lean spectral inverse "+str(g))
        q1 = (H-mm(mm(Jf[:,cc],minv(Jf[np.ix_(rr,cc)])),H[rr]))%p
        q2 = (H-mm(mm(Jf[:,sc],Pi),H[sr]))%p
        # Alternate pivot choices may change representatives, not the
        # projected equation modulo the spectral image. Check the difference.
        delta = (q2-q1)%p
        eq(delta,mm(mm(Jf[:,sc],Pi),delta[sr]),"spectral quotient transport")
        archive_Q.append(q1)
        lean_Q.append(q2)

    Q = np.vstack(archive_Q)
    QL = np.vstack(lean_Q)
    with np.load(io.BytesIO(raw_stack),allow_pickle=False) as s:
        expected = s["Q"]
        rows = s["rows"].tolist()
        require(s["columns"].tolist()==list(range(84)),"original residual columns")
        require(s["names"].tolist()==["EE","M-moving-0","M-moving-1","H","reflected",
                "mode1-0-0--1","mode1-0-1--1","mode2-0-0--1","mode2-0-1--1"],
                "original residual group order")
        eq(Q,expected,"all 48384 original residual coefficients")
    eq(rows,array_literal(L,"minorRows"),"original residual row order")
    require(len(rows)==len(set(rows))==84 and all(0<=i<576 for i in rows),"minor rows")
    Rminor = QL[rows]
    require(detmod(Rminor)==1785,"literal residual determinant")
    eq(Rminor,Q[rows],"original residual minor vs Lean pivot convention")
    eq(Rminor,[array_literal(wit,"residualRowsRow"+str(i)) for i in range(84)],
       "original 84-square residual minor vs Lean literals")
    eq(minv(Rminor),[array_literal(wit,"residualLeftRowsRow"+str(i)) for i in range(84)],
       "independently regenerated residual inverse vs Lean literals")

    return {"archive_sha256":[RESIDUAL,ANCHOR],"member_sha256":checked_members,
            "lean_git_blobs":RESIDUAL_PINS,
            "rational_normal_solved_coordinates":60,"fixed_free_coordinates":4,
            "normal_exact_equations":144,"original_anchor_coordinates":1024,
            "moving_velocity_coordinates":512,"frame_coefficients":9*4*8,
            "selected_coordinates":172,"omitted_coordinates":84,
            "cyclic_coefficients":64,"physical_jacobian_coefficients":45056,
            "physical_minor_coefficients":29584,"physical_inverse_coefficients":29584,
            "physical_minor_mod3943":2776,"intrinsic_schur_derivative_mod3943":2831,
            "H_coefficients":48384,"Q_coefficients":48384,
            "spectral_pivots":9,"residual_minor_coordinates":7056,
            "residual_inverse_coordinates":7056,
            "full_Q_same_representative":bool(np.array_equal(Q,QL)),
            "spectral_quotient_transport":True,"mismatches":0,
            "lean_kernel_receipt":False,
            "scope":"Independent rational normal at original four free coordinates, exact moving references, all original modular residual coefficients, nine Lean H/pivot bindings and original selected minor; alternate normalized rational Lean lift is compared modulo 3943, not asserted equal over Q."}


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1])
    a.add_argument("--four-slot",type=Path,required=True)
    a.add_argument("--nonlinear",type=Path,required=True)
    a.add_argument("--residual",type=Path,help="original residual closure ZIP")
    a.add_argument("--anchor",type=Path,help="original actual-anchor relative closure ZIP")
    a.add_argument("--receipt",type=Path)
    args=a.parse_args()
    require((args.residual is None)==(args.anchor is None),"supply both --residual and --anchor")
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
    if args.residual is not None:
        result["residual"]=residual_source_check(args.root,args.residual,args.anchor)
    output=json.dumps(result,indent=2)+"\n"
    if args.receipt:
        with args.receipt.open("x") as f: f.write(output)
    print(output,end="")

if __name__=="__main__":
    main()
