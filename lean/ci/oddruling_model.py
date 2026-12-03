#!/usr/bin/env python3
"""Pure-Python replica of `Brent.Paper2.Nonlinear.OddRuling.minor` over ZMod 1013
and of `OddRuling.alternativeMinor` (its last row replaced by the first unit
coordinate). Mirrors `OddRulingOperator.lean`; `Fin.ofNat n x` is `x % n`.
The replica is untrusted: Lean re-evaluates each entry in the kernel.
"""

import re

import oddjet_model as m

P = 1013
DATA = m.NONLINEAR / "OddRulingData.lean"


def _literal(name):
    text = DATA.read_text()
    match = re.search(rf"^def {name}\b[^\n]*?:=\s*!\[([^\n]*)\]", text, re.M)
    if match is None:
        raise SystemExit(f"Missing literal {name}")
    return match[1]


def _pairs(name):
    return [tuple(int(x) for x in t.split(",")) for t in re.findall(r"\(([^)]*)\)", _literal(name))]


def setup():
    m.use_modulus(P)


ELL = 1


def mu():
    return m.div(-(ELL + m.CG + m.A * m.PP), 1 + m.PP * ELL)


def el():
    return m.div(mu() * m.mix(0, 0) - m.mix(2, 0), mu() - ELL)


def em():
    return m.div(m.mix(2, 0) - ELL * m.mix(0, 0), mu() - ELL)


def ruling_row(quadratic, i, j, L, Rr):
    p = m.P
    g = i // 16
    ch = j // 112 % 2
    k = j // 16 % 7
    row = (i // 4) % 4
    col = i % 4
    t = (j // 4) % 4
    a, b = L["r"], Rr["r"]
    if g != j // 224 or col != j % 4:
        return 0
    if ch == 0 and k == (2 if quadratic else 5):
        coef = 1 if quadratic else 1 + m.PP * ELL
        return coef * m.det(m.block(a, g)) * m.block(m.mul(m.tr(a), m.OM), g)[row][t] % p
    if ch == 1 and k == (4 if quadratic else 5):
        coef = 1 if quadratic else 1 + m.PP * mu()
        return -(coef * m.det(m.block(b, g)) * m.block(m.mul(m.tr(b), m.OM), g)[row][t]) % p
    return 0


def operator_row(i, samples, L, Rr, points, boundary):
    if i < 1248:
        return [m.point_row(samples[(i // 104) % 12], i % 104, j) for j in range(448)]
    if i < 1376:
        c, d = boundary[((i - 1248) // 64) % 2]
        return [m.eval_row(c, d, (i - 1248) % 64, j, False) for j in range(448)]
    if i < 1440:
        return [m.eval_row(em(), -el() % m.P, (i - 1376) % 64, j, True) for j in range(448)]
    if i < 1472:
        return [ruling_row(False, (i - 1440) % 32, j, L, Rr) for j in range(448)]
    return [ruling_row(True, (i - 1472) % 32, j, L, Rr) for j in range(448)]


def selected():
    sel = [int(x) for x in _literal("selected").split(",")]
    assert len(sel) == 448
    return sel


def minor():
    setup()
    assert mu() == 803
    points = _pairs("points")
    boundary = _pairs("boundaryPoints")
    assert len(points) == 12 and len(boundary) == 2
    L, Rr = m.ref(ELL), m.ref(mu())
    m.POINTS["ruling"] = points
    samples = [m.sample("ruling", i, L, Rr) for i in range(12)]
    return [operator_row(s, samples, L, Rr, points, boundary) for s in selected()]


def alternative_minor():
    base = minor()
    return base[:447] + [[int(j == 0) for j in range(448)]]


if __name__ == "__main__":
    a = minor()
    print("OddRuling.minor det", m.det(a))
    print("alternative det", m.det(alternative_minor()))


def reduced_minor():
    """`ReducedOddRank.minor`: 220 operator rows restricted to the left chart,
    completed by the four unit coordinates `extra`."""
    text = (m.NONLINEAR / "ReducedOddRankMinor.lean").read_text()
    body = text.split("def selected : Fin 220 → Fin 1504 :=", 1)[1]
    sel = [int(x) for x in body.split("![", 1)[1].split("]", 1)[0].split(",")]
    extra = [int(x) for x in text.split("def extra : Fin 4 → Fin 224 := ![", 1)[1]
             .split("]", 1)[0].split(",")]
    assert len(sel) == 220 and len(extra) == 4
    setup()
    assert mu() == 803
    points = _pairs("points")
    boundary = _pairs("boundaryPoints")
    L, Rr = m.ref(ELL), m.ref(mu())
    m.POINTS["ruling"] = points
    samples = [m.sample("ruling", i, L, Rr) for i in range(12)]
    left = [224 * (k // 112) + k % 112 for k in range(224)]
    rows = []
    for i in range(224):
        if i < 220:
            full = operator_row(sel[i % 220], samples, L, Rr, points, boundary)
            rows.append([full[c] for c in left])
        else:
            rows.append([int(k == extra[(i - 220) % 4]) for k in range(224)])
    return rows
