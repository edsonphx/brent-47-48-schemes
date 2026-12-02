#!/usr/bin/env python3
"""Pure-Python replica of `ActualAnchor.residualMinor` (84 by 84 over ZMod 3943).

Mirrors `ActualAnchorInputData`, `ActualAnchorMatrixOperations`,
`ActualAnchorGroups`, `ActualAnchorCoefficient` and
`Spectral.TransferJacobian`; `Fin.ofNat n x` is `x % n`. The replica is
untrusted: Lean re-evaluates each entry in the kernel.
"""

import ast
import re
from pathlib import Path

P = 3943
ROOT = Path(__file__).resolve().parent.parent
RESIDUAL = ROOT / "Brent/Paper2/Residual"
SOURCE = (RESIDUAL / "ActualAnchorInputData.lean").read_text()


def literal(name):
    match = re.search(rf"^def {name}\b[^\n]*?:=\s*\n?\s*([#!]\[[^\n]+)", SOURCE, re.M)
    if match is None:
        raise SystemExit(f"Missing literal {name}")
    return ast.literal_eval(match[1].strip().lstrip("#!").replace("#", ""))


PACKED_T = literal("packedT")
PACKED_V = literal("packedVelocity")
PACKED_W = literal("packedW")
OMITTED = literal("omitted")
SPECTRAL_ROWS = literal("spectralRows")
MINOR_ROWS = literal("minorRows")
assert len(OMITTED) == 84 and len(SPECTRAL_ROWS) == 46 and len(MINOR_ROWS) == 84


def get(a, i, d):
    return a[i] if i < len(a) else d


def zeros(r, c=8):
    return [[0] * c for _ in range(r)]


def eye(n=8):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mul(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) % P for c in bt] for r in a]


def add(*ms):
    return [[sum(v) % P for v in zip(*rows)] for rows in zip(*ms)]


def neg(a):
    return [[-x % P for x in r] for r in a]


def sub(a, b):
    return add(a, neg(b))


def smul(c, a):
    return [[c * x % P for x in r] for r in a]


def bracket(a, b):
    return sub(mul(a, b), mul(b, a))


def inverse(m):
    n = len(m)
    a = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(m)]
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] % P), None)
        if p is None:
            raise ValueError("singular")
        a[k], a[p] = a[p], a[k]
        v = pow(a[k][k], -1, P)
        a[k] = [x * v % P for x in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                c = a[i][k]
                a[i] = [(x - c * y) % P for x, y in zip(a[i], a[k])]
    return [r[n:] for r in a]


def det(m):
    a = [list(r) for r in m]
    n, d = len(a), 1
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] % P), None)
        if p is None:
            return 0
        if p != k:
            a[k], a[p] = a[p], a[k]
            d = -d
        d = d * a[k][k] % P
        v = pow(a[k][k], -1, P)
        for i in range(k + 1, n):
            if a[i][k]:
                c = a[i][k] * v % P
                a[i] = [(x - c * y) % P for x, y in zip(a[i], a[k])]
    return d % P


def parity(k):
    return k // 2 % 2


def unpack(e, x):
    return [[get(x, i * 4 + j % 4, 0) % P if (i // 4 + j // 4) % 2 == e else 0
             for j in range(8)] for i in range(8)]


def T(g, k):
    return unpack(parity(k), get(get(PACKED_T, g, []), k, []))


def velocity(g, k):
    return unpack(k // 2, get(get(PACKED_V, g, []), k, []))


def W(g, k, i):
    return get(get(get(PACKED_W, g, []), k, []), i, 0) % P


def normal_receiver(k):
    return velocity(0, k) if k < 4 else zeros(8)


def mode(g):
    return 0 if g < 5 else 1 if g < 7 else 2


def moving(g):
    return g in (1, 2)


def permute(m, t):
    """`t` is a slice function k -> 8x8; returns the permuted slices as a list."""
    s = [t(k) for k in range(8)]
    if m == 0:
        return s
    if m == 1:
        return [[[s[j][k][i] for j in range(8)] for i in range(8)] for k in range(8)]
    return [[[s[j][i][k] for j in range(8)] for i in range(8)] for k in range(8)]


def combine(g, t, k):
    ps = permute(mode(g), t)
    return add(*[smul(W(g, k, i), ps[i]) for i in range(8)])


def tt(g, l, k):
    return combine(g, lambda q: T(l, q), k)


def regular_receiver(g, k):
    if g == 1:
        return velocity(0, k)
    if g == 2:
        return velocity(1, k)
    if mode(g) == 0:
        return tt(g, 0, k)
    n = combine(g, normal_receiver, k)
    t = tt(g, 0, k)
    return [[n[i][j] if j < 4 else t[i][j] for j in range(8)] for i in range(8)]


def group(g):
    Y = [add(tt(g, 0, k), tt(g, 1, k)) for k in range(4)]
    R = [regular_receiver(g, k) for k in range(4)]
    S = [tt(g, 1, k) for k in range(4)]
    Yi, Ri, Si = inverse(Y[0]), inverse(R[0]), inverse(S[0])
    A = [mul(Y[k], Yi) for k in range(4)]
    F0 = [mul(R[k], Ri) for k in range(4)]
    F1 = [mul(S[k], Si) for k in range(4)]
    B = [sub(F0[k], F1[k]) for k in range(4)]
    Bi = inverse(B[2])
    X = mul(B[1], Bi)
    Z = mul(B[3], Bi)
    U = mul(R[0] if moving(g) else tt(g, 0, 0), Yi)
    V = eye() if moving(g) else sub(eye(), U)
    C = mul(B[2], sub(mul(mul(V, F0[2]), U), mul(mul(U, F1[2]), V)))
    D = mul(mul(B[2], F0[2] if moving(g) else add(mul(V, F0[2]), mul(U, F1[2]))), Bi)
    return dict(Yinv=Yi, Cinv=inverse(C), a=A[1], b=A[2], c=A[3], X=X, Z=Z, D=D)


def row(i):
    return (i // 4) % 8


def col(e, i):
    return (i % 4 + 4 * ((i // 16 + e) % 2)) % 8


def elementary(e, k):
    return [[int(i == row(k) and j == col(e, k)) for j in range(8)] for i in range(8)]


def error(e):
    n = OMITTED[e]
    l = (n // 32) % 8
    j = n % 32
    return lambda k: elementary(parity(l), j) if k == l else zeros(8)


def comm_diff(a, b, u, v):
    return add(bracket(u, b), bracket(a, v))


def entry(K, B, i):
    j = i % 32
    return K[row(j)][col(1, j)] if i < 32 else B[row(j)][col(0, j)]


def hcol(g, G, e):
    E = [combine(g, error(e), k) for k in range(4)]
    u = mul(sub(E[1], mul(G["a"], E[0])), G["Yinv"])
    v = mul(sub(E[2], mul(G["b"], E[0])), G["Yinv"])
    w = mul(sub(E[3], mul(G["c"], E[0])), G["Yinv"])
    L = add(comm_diff(G["a"], G["c"], u, w),
            neg(mul(G["X"], comm_diff(G["b"], G["c"], v, w))),
            mul(G["Z"], comm_diff(G["b"], G["a"], v, u)))
    K = neg(mul(L, G["Cinv"]))
    L2 = add(bracket(u, G["Z"]), bracket(G["X"], w),
             mul(mul(G["Z"], v), G["X"]), neg(mul(mul(G["X"], v), G["Z"])))
    B = sub(neg(mul(K, G["D"])), zeros(8) if moving(g) else L2)
    return [entry(K, B, i) for i in range(64)]


def jac(a, b, c, X, Z):
    out = zeros(64, 64)
    for j in range(64):
        k = j % 32
        dX = elementary(1, k) if j < 32 else zeros(8)
        dZ = zeros(8) if j < 32 else elementary(0, k)
        first = add(bracket(dX, Z), bracket(X, dZ))
        second = add(bracket(a, dZ), bracket(dX, c), mul(mul(dZ, b), X), mul(mul(Z, b), dX),
                     neg(mul(mul(dX, b), Z)), neg(mul(mul(X, b), dZ)))
        for i in range(64):
            r = i % 32
            out[i][j] = first[row(r)][col(1, r)] if i < 32 else second[row(r)][col(0, r)]
    return out


def qgroup(g):
    G = group(g)
    J = jac(G["a"], G["b"], G["c"], G["X"], G["Z"])
    H = [list(r) for r in zip(*[hcol(g, G, e) for e in range(84)])]   # 64 x 84
    pivot = [[J[SPECTRAL_ROWS[i]][j] for j in range(46)] for i in range(46)]
    ji = [r[:46] for r in J]
    hs = [H[SPECTRAL_ROWS[i]] for i in range(46)]
    return sub(H, mul(mul(ji, inverse(pivot)), hs)), pivot


def residual_minor():
    groups = {}
    rows = []
    for r in MINOR_ROWS:
        g = r // 64
        if g not in groups:
            groups[g] = qgroup(g)[0]
        rows.append(groups[g][r % 64])
    return rows


if __name__ == "__main__":
    m = residual_minor()
    print("residualMinor det", det(m), "groups", sorted({r // 64 for r in MINOR_ROWS}))
