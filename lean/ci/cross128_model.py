#!/usr/bin/env python3
"""Pure-Python replica of `GenericCrossRank128.restrictedMinor g` over ZMod 1013.

Mirrors `GenericCrossRank128Minor`, `CrossPolynomialOperator.sample`/`projector`,
`CrossCoefficient.pointRow` and `SmallDet.coeff`, evaluated at
`view OddRankWitness.witness` (the OddRuling references at ell = 1 and
mu = 803). `Fin.ofNat n x` is `x % n`. Untrusted: Lean re-evaluates every
entry in the kernel.
"""

import re

import oddjet_model as m
import oddruling_model as r

SOURCE = (m.NONLINEAR / "GenericCrossRank128Minor.lean").read_text()


def selected():
    body = SOURCE.split("def selected : Fin 128 → Fin 576 :=", 1)[1]
    sel = [int(x) for x in body.split("![", 1)[1].split("]", 1)[0].split(",")]
    assert len(sel) == 128
    return sel


def kron(a, b):
    return m.kron(a, b)


def matpow(a, n):
    return m.mpow(a, n)


def det3(a):
    return m.det(a)


def coeff(a, k):
    p = m.P
    if k == 0:
        return m.det(a)
    if k == 1:
        return -sum(m.det([[a[x][y] for y in range(4) if y != i] for x in range(4) if x != i])
                    for i in range(4)) % p
    if k == 2:
        return sum(a[i][i] * a[j][j] - a[i][j] * a[j][i]
                   for i in range(4) for j in range(i + 1, 4)) % p
    if k == 3:
        return -sum(a[i][i] for i in range(4)) % p
    return 1 if k == 4 else 0


def projector(h, j, g):
    a = m.mul(h, j)
    ap, am = m.block(a, g), m.block(a, 1 - g)
    L = kron(ap, m.eye(4))
    D = kron(m.eye(4), m.tr(am))
    Lp = [matpow(L, i) for i in range(4)]
    Dp = [matpow(D, i) for i in range(4)]
    total = m.add(m.add(m.mul(Lp[0], Dp[3]), m.mul(Lp[1], Dp[2])),
                  m.add(m.mul(Lp[2], Dp[1]), m.mul(Lp[3], Dp[0])))
    for k in range(3):
        inner = [[0] * 16 for _ in range(16)]
        for i in range(3):
            if i <= k:
                inner = m.add(inner, m.mul(Lp[i], Dp[k - i]))
        total = m.add(total, m.smul(coeff(ap, k + 1), inner))
    return m.mul(total, kron(m.eye(4), m.tr(m.block(j, 1 - g))))


def qv(ref, c):
    return (1 + ref["s"] * c + ref["b"] * c * c) % m.P


def sample(left, right, g, c, d):
    h = m.add(right["r"], m.smul(d, right["u"]))
    j = m.add(left["j0"], m.smul(c, left["j1"]))
    hs = m.add(left["r"], m.smul(c, left["u"]))
    js = m.add(right["j0"], m.smul(d, right["j1"]))
    K = kron(m.block(m.mul(h, j), g), m.tr(m.block(m.mul(j, h), 1 - g)))
    return dict(K=K, P=projector(h, j, g), Q=projector(hs, js, g),
                q=qv(left, c) * qv(right, d) % m.P, c=c, d=d)


def point_row(s, i, j):
    ty = i // 16
    ch = j // 80
    k = (j // 16) % 5
    t, e = i % 16, j % 16
    c, d = s["c"], s["d"]
    mo = [c, d, c * c, c * d, d * d][k] % m.P
    if ty == 0:
        if ch == 0:
            return mo * s["q"] % m.P if e == t else 0
        return mo * s["K"][t][e] % m.P
    if ty == 1:
        return mo * s["P"][t][e] % m.P if ch == 0 else 0
    return mo * s["Q"][t][e] % m.P if ch == 1 else 0


def retained(k):
    return k + 16 if k < 80 else k + 32


def restricted_minor(g):
    r.setup()
    left, right = m.ref(r.ELL), m.ref(r.mu())
    points = r._pairs("points")
    cache = {}
    rows = []
    for s in selected():
        c, d = points[s // 48]
        key = (c, d)
        if key not in cache:
            cache[key] = sample(left, right, g, c, d)
        rows.append([point_row(cache[key], s % 48, retained(k)) for k in range(128)])
    return rows


def schur_certificate(minor):
    """Eliminate the first channel using four sets of 16 scalar equations."""
    pivot_rows = [i for i, row in enumerate(selected())
                  if row // 48 < 4 and row % 48 < 16]
    assert len(pivot_rows) == 64
    pivot_set = set(pivot_rows)
    order = pivot_rows + [i for i in range(128) if i not in pivot_set]
    rows = [minor[i] for i in order]
    leading = [[rows[16 * i][16 * j] for j in range(4)] for i in range(4)]
    assert all(rows[i][j] == leading[i // 16][j // 16] * (i % 16 == j % 16)
               for i in range(64) for j in range(64))
    leading_inverse = m.inverse(leading)
    assert m.mul(leading_inverse, leading) == m.eye(4)
    upper_right = [row[64:] for row in rows[:64]]
    lower_left = [row[:64] for row in rows[64:]]
    lower_right = [row[64:] for row in rows[64:]]
    solved = [[sum(leading_inverse[i // 16][k] * upper_right[16 * k + i % 16][j]
                   for k in range(4)) % m.P for j in range(64)] for i in range(64)]
    leading_block = [row[:64] for row in rows[:64]]
    assert m.mul(leading_block, solved) == upper_right
    reduced = m.sub(lower_right, m.mul(lower_left, solved))
    reduced_inverse = m.inverse(reduced)
    assert m.mul(reduced_inverse, reduced) == m.eye(64)
    inversions = sum(a > b for i, a in enumerate(order) for b in order[i + 1:])
    sign = (-1) ** inversions
    assert m.det(minor) == sign * pow(m.det(leading), 16, m.P) * m.det(reduced) % m.P
    return leading, reduced


if __name__ == "__main__":
    for g in range(2):
        minor = restricted_minor(g)
        leading, reduced = schur_certificate(minor)
        print("restrictedMinor", g, "det", m.det(minor),
              "leading 4x4 det", m.det(leading), "Schur 64x64 det", m.det(reduced))
