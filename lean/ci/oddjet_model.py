#!/usr/bin/env python3
"""Pure-Python replica of `Brent.Paper2.Nonlinear.OddJet.minor` over ZMod 1021.

The matrix helpers are shared with `oddruling_model.py` (ZMod 1013) through
`use_modulus`.

Every function mirrors the Lean definition of the same name in
`OddJetOperator.lean` and `CrossRuling.lean`; `Fin.ofNat n x` is `x % n`.
The replica is untrusted: Lean re-evaluates each entry in the kernel.
"""

import re
from fractions import Fraction
from pathlib import Path

P = 1021  # rebound by use_modulus
ROOT = Path(__file__).resolve().parent.parent
NONLINEAR = ROOT / "Brent/Paper2/Nonlinear"


def inv_scalar(x):
    x %= P
    return pow(x, -1, P) if x else 0


def div(a, b):
    return a * inv_scalar(b) % P


def load_raw():
    text = (NONLINEAR / "OddRulingData.lean").read_text()
    body = text.split("def raw : Array Rat := #[", 1)[1].split("]", 1)[0]
    vals = []
    for tok in re.split(r"[,\s]+", body.strip()):
        if tok:
            vals.append(Fraction(tok))
    return vals


RAW = load_raw()


def red(q):
    return div(q.numerator % P, q.denominator % P)


def val(i):
    return red(RAW[i]) if i < len(RAW) else 0


A, CG, PP = val(0), val(1), val(2)


def zeros(r, c=None):
    return [[0] * (r if c is None else c) for _ in range(r)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mul(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) % P for c in bt] for r in a]


def add(a, b):
    return [[(x + y) % P for x, y in zip(r, s)] for r, s in zip(a, b)]


def sub(a, b):
    return [[(x - y) % P for x, y in zip(r, s)] for r, s in zip(a, b)]


def smul(c, a):
    return [[c * x % P for x in r] for r in a]


def tr(a):
    return [list(r) for r in zip(*a)]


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


def Rk(k):
    return [[val(3 + 64 * k + 8 * i + j) for j in range(8)] for i in range(8)]


OM = [[val(259 + 8 * i + j) for j in range(8)] for i in range(8)]
ZM = [[val(323 + 8 * i + j) for j in range(8)] for i in range(8)]


def use_modulus(p):
    """Rebind the field and the constants read from `OddRulingData.raw`."""
    global P, A, CG, PP, OM, ZM
    P = p
    A, CG, PP = val(0), val(1), val(2)
    OM = [[val(259 + 8 * i + j) for j in range(8)] for i in range(8)]
    ZM = [[val(323 + 8 * i + j) for j in range(8)] for i in range(8)]


def block(a, g):
    return [[a[(4 * g + i) % 8][(4 * g + j) % 8] for j in range(4)] for i in range(4)]


def kron(a, b):
    return [[a[i // 4][j // 4] * b[i % 4][j % 4] % P for j in range(16)] for i in range(16)]


def ref(x):
    r = add(Rk(0), smul(x, Rk(1)))
    u = mul(inverse(mul(tr(r), OM)), ZM)
    j0 = inverse(r)
    a = mul(u, j0)
    s = div(sum(a[i][i] for i in range(4)), 2)
    b = sub(smul(s, a), mul(a, a))[0][0]
    j1 = mul(j0, sub(smul(s, eye(8)), a))
    return dict(r=r, u=u, j0=j0, j1=j1, s=s, b=b)


def ell(o):
    return 837 if o == 0 else 849


def mu(o):
    return div(-(ell(o) + CG + A * PP), 1 + PP * ell(o))


POINTS = {
    0: [(3, 66), (3, 960), (4, 81), (4, 215), (6, 344), (6, 944), (8, 469), (8, 995), (10, 334), (10, 367),
        (14, 99), (14, 640), (17, 167), (17, 734), (19, 179), (19, 257), (20, 321), (20, 1018), (23, 178), (23, 746)],
    1: [(3, 597), (3, 860), (4, 90), (4, 940), (5, 194), (5, 1015), (21, 34), (21, 206), (23, 178), (23, 590),
        (25, 596), (25, 882), (26, 434), (26, 816), (27, 480), (27, 942), (30, 169), (30, 706), (31, 164), (31, 989)],
}


def mix(i, j):
    return val(387 + 4 * i + j)


def el(o):
    return div(mu(o) * mix(0, 0) - mix(2, 0), mu(o) - ell(o))


def em(o):
    return div(mix(2, 0) - ell(o) * mix(0, 0), mu(o) - ell(o))


def mon(c, d, ch, k):
    return [c, d, c * c, c * d, d * d, c ** 3 if ch == 0 else d ** 3, c * d * d][k] % P


def comm(a):
    return sub(kron(a, eye(4)), kron(eye(4), tr(a)))


def mpow(a, n):
    r = eye(len(a))
    for _ in range(n):
        r = mul(r, a)
    return r


def sample(o, i, L, Rr):
    c, d = POINTS[o][i]
    a, b = L, Rr
    J = add(a["j0"], smul(c, a["j1"]))
    Js = add(b["j0"], smul(d, b["j1"]))
    AA = mul(add(b["r"], smul(d, b["u"])), J)
    AS = mul(add(a["r"], smul(c, a["u"])), Js)
    K = [kron(block(AA, g), eye(4)) for g in range(2)]
    T = [mul(comm(block(AA, g)), kron(eye(4), tr(block(J, g)))) for g in range(2)]
    Ts = [mul(comm(block(AS, g)), kron(eye(4), tr(block(Js, g)))) for g in range(2)]
    trace = [[tr(mul(J, mpow(AA, n))) for n in range(4)],
             [tr(mul(Js, mpow(AS, n))) for n in range(4)]]
    qm = (1 + b["s"] * d + b["b"] * d * d) % P
    return dict(K=K, T=T, Ts=Ts, trace=trace, qm=qm, c=c, d=d)


def point_row(S, i, j):
    g = (j // 224) % 2
    ch = j // 112 % 2
    k = (j // 16) % 7
    e = j % 16
    mo = mon(S["c"], S["d"], ch, k)
    if i < 96:
        gr = i // 48
        ty = i // 16 % 3
        t = i % 16
        if g != gr:
            return 0
        if ty == 0:
            if ch == 0:
                return S["qm"] * mo % P if t == e else 0
            return -(S["K"][g][t][e] * mo) % P
        if ty == 1:
            return S["T"][g][t][e] * mo % P if ch == 0 else 0
        return S["Ts"][g][t][e] * mo % P if ch == 1 else 0
    chart = (i - 96) // 4
    power = (i - 96) % 4
    if ch != chart:
        return 0
    return mo * S["trace"][chart % 2][power][(4 * g + e // 4) % 8][(4 * g + e % 4) % 8] % P


def eval_row(c, d, i, j, leading):
    g = j // 224
    ch = j // 112 % 2
    k = (j // 16) % 7
    if i // 32 == g and i // 16 % 2 == ch and i % 16 == j % 16:
        return 0 if (leading and k < 5) else mon(c, d, ch, k)
    return 0


def boundary_points(o):
    return [(583, 456), (674, 945)] if o == 0 else [(456, 583), (945, 674)]


def ruling_row(o, i, j, L, Rr):
    g = (i // 16) % 2
    ch = j // 112 % 2
    k = j // 16 % 7
    row = (i // 4) % 4
    col = i % 4
    t = (j // 4) % 4
    a, b = L["r"], Rr["r"]
    if g != j // 224 or col != j % 4:
        return 0
    if ch == 0 and k == 5:
        return (1 + PP * ell(o)) * det(block(a, g)) * block(mul(tr(a), OM), g)[row][t] % P
    if ch == 1 and k == 5:
        return -((1 + PP * mu(o)) * det(block(b, g)) * block(mul(tr(b), OM), g)[row][t]) % P
    return 0


def selected():
    text = (NONLINEAR / "OddJetOperator.lean").read_text()
    body = text.split("def selected : Fin 448 → Fin 1536 :=", 1)[1]
    body = body.split("![", 1)[1].split("]", 1)[0]
    sel = [int(x) for x in body.split(",")]
    assert len(sel) == 448
    return sel


def operator_row(o, i, samples, L, Rr):
    if i < 1248:
        return [point_row(samples[i // 104], i % 104, j) for j in range(448)]
    if i < 1376:
        c, d = boundary_points(o)[((i - 1248) // 64) % 2]
        return [eval_row(c, d, (i - 1248) % 64, j, False) for j in range(448)]
    if i < 1440:
        return [eval_row(em(o), -el(o) % P, (i - 1376) % 64, j, True) for j in range(448)]
    if i < 1472:
        return [ruling_row(o, (i - 1440) % 32, j, L, Rr) for j in range(448)]
    return [eval_row(div(ell(o), A), div(mu(o), A), (i - 1472) % 64, j, False) for j in range(448)]


def minor(o):
    L, Rr = ref(ell(o)), ref(mu(o))
    samples = [sample(o, i, L, Rr) for i in range(12)]
    return [operator_row(o, s, samples, L, Rr) for s in selected()]


if __name__ == "__main__":
    print("el/em", el(0), em(0), el(1), em(1))
    for o in range(2):
        m = minor(o)
        print("minor", o, "det", det(m))
