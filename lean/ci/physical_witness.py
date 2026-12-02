#!/usr/bin/env python3
"""Regenerate Brent/Paper2/Residual/ActualAnchorPhysicalWitness.lean.

The witness is untrusted. It contains the 173x173 augmented physical minor
modulo 3943 (column-major), a left inverse of its leading 172x172 block, and a
solution of the bordered column. Lean checks every number in the kernel:
the minor entries against the definitions in ActualAnchorPhysical, the left
inverse against the minor, and the bordered solve plus the Schur scalar.

Pure Python, no third-party packages. Run from lean/:
    python3 ci/physical_witness.py            # rewrite the witness module
    python3 ci/physical_witness.py --check    # fail if the module is stale
"""

import ast
import re
import sys
from pathlib import Path

P = 3943
ROOT = Path(__file__).resolve().parent.parent
RESIDUAL = ROOT / "Brent/Paper2/Residual"
OUT = RESIDUAL / "ActualAnchorPhysicalWitness.lean"


def literal(source, name):
    match = re.search(rf"^def {name}\b[^\n]*?:=\s*([#!]\[[^\n]+)", source, re.M)
    if match is None:
        raise SystemExit(f"Missing literal {name}")
    return ast.literal_eval(match[1].strip().lstrip("#!").replace("#", ""))


def row_col(parity, index):
    return index // 4, index % 4 + 4 * ((index // 16 + parity) % 2)


def zeros(r, c):
    return [[0] * c for _ in range(r)]


def unpack(parity, entries):
    m = zeros(8, 8)
    for index, entry in enumerate(entries):
        i, j = row_col(parity, index)
        m[i][j] = entry
    return m


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) % P
             for j in range(len(b[0]))] for i in range(len(a))]


def add(a, b):
    return [[(x + y) % P for x, y in zip(r, s)] for r, s in zip(a, b)]


def sub(a, b):
    return [[(x - y) % P for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(c, a):
    return [[c * x % P for x in r] for r in a]


def inverse(m):
    n = len(m)
    a = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(m)]
    for k in range(n):
        p = next(i for i in range(k, n) if a[i][k] % P)
        a[k], a[p] = a[p], a[k]
        v = pow(a[k][k], -1, P)
        a[k] = [x * v % P for x in a[k]]
        for i in range(n):
            if i != k and a[i][k]:
                c = a[i][k]
                a[i] = [(x - c * y) % P for x, y in zip(a[i], a[k])]
    return [r[n:] for r in a]


def compute():
    def first(*names):
        return next((RESIDUAL / n).read_text() for n in names if (RESIDUAL / n).exists())
    data = first("ActualAnchorInputData.lean", "ActualAnchorData.lean")
    physical = (RESIDUAL / "ActualAnchorPhysical.lean").read_text()
    coefficient_source = first("ActualAnchorPhysicalData.lean", "ActualAnchorPhysical.lean")
    packed = literal(data, "packedT")
    velocity = literal(data, "packedVelocity")
    selected = literal(data, "selected")
    retained = literal(physical, "retained")
    body = coefficient_source.split("def coefficient", 1)[1].split("def ref", 1)[0]
    coefficient = [[[int(x) for x in row.split(",")] for row in m.split(";")]
                   for m in re.findall(r"!!\[(.*?)\]", body, re.S)]
    assert len(coefficient) == 2 and all(len(c) == 8 for c in coefficient)
    T = [[unpack(k // 2 % 2, packed[g][k]) for k in range(8)] for g in range(2)]
    gen, basis = [], []
    for g in range(2):
        gen.append(mul(T[g][6], inverse(T[g][4])))
        powers = [T[g][4]]
        for _ in range(7):
            powers.append(mul(gen[g], powers[-1]))
        basis.append(powers)
    direction = [[None] * 88 for _ in range(2)]
    for g in range(2):
        for j in range(88):
            if j < 64:
                dR, dG = zeros(8, 8), zeros(8, 8)
                if j < 32:
                    i0, j0 = row_col(0, j)
                    dR[i0][j0] = 1
                else:
                    i0, j0 = row_col(1, j - 32)
                    dG[i0][j0] = 1
                deriv = [dR]
                for n in range(7):
                    deriv.append(add(mul(dG, basis[g][n]), mul(gen[g], deriv[-1])))
                direction[g][j] = [
                    [[sum(coefficient[g][k][l] * deriv[2 * l + k // 2 % 2][a][b]
                          for l in range(4)) % P for b in range(8)] for a in range(8)]
                    for k in range(8)]
            else:
                kk = retained[(j - 64) // 4]
                direction[g][j] = [basis[g][2 * ((j - 64) % 4) + k // 2 % 2]
                                   if k == kk else zeros(8, 8) for k in range(8)]
    jac = zeros(256, 176)
    for i in range(256):
        k, l = i // 32, i % 32
        a, b = row_col(k // 2 % 2, l)
        for j in range(176):
            jac[i][j] = direction[j // 88][j % 88][k][a][b]
    flat = [[T[0][k][l // 8][l % 8] for l in range(64)] for k in range(8)]
    rows, cols = [4, 5, 6, 7], [0, 1, 4, 5]
    B = inverse([[flat[r][c] for c in cols] for r in rows])
    A_cols = [[flat[k][c] for c in cols] for k in range(8)]
    A_rows = [flat[r] for r in rows]

    def normal(d):
        V = [[d[k][l // 8][l % 8] for l in range(64)] for k in range(8)]
        V_cols = [[V[k][c] for c in cols] for k in range(8)]
        V_rows = [V[r] for r in rows]
        V_rc = [[V[r][c] for c in cols] for r in rows]
        S = sub(V, mul(mul(V_cols, B), A_rows))
        S = sub(S, mul(mul(A_cols, B), V_rows))
        S = add(S, mul(mul(mul(mul(A_cols, B), V_rc), B), A_rows))
        return S[0][2]

    receiver = [unpack(k // 2, velocity[0][k]) if k < 4 else zeros(8, 8) for k in range(8)]
    assert normal(receiver) == 2831
    aug = [[jac[selected[i]][j] for j in range(173)] for i in range(172)]
    aug.append([normal(direction[0][j]) if j < 88 else 0 for j in range(173)])
    top = [r[:172] for r in aug[:172]]
    left = inverse(top)
    assert mul(left, top) == [[int(i == j) for j in range(172)] for i in range(172)]
    x = [sum(left[i][k] * aug[k][172] for k in range(172)) % P for i in range(172)]
    assert all(sum(top[i][k] * x[k] for k in range(172)) % P == aug[i][172] for i in range(172))
    schur = (aug[172][172] - sum(aug[172][k] * x[k] for k in range(172))) % P
    assert schur == 2052, schur
    return aug, left, x


def render(aug, left, x):
    def arr(v):
        return "#[" + ",".join(map(str, v)) + "]"
    out = ["/-! Untrusted witness data for `ActualAnchorPhysical`, generated by",
           "`ci/physical_witness.py`. Nothing here is assumed: every entry is",
           "checked in the kernel against the Lean definitions of the minors.",
           "",
           "* `minorCol j` is column `j` of the 173-by-173 augmented physical minor",
           "  modulo 3943; rows 0 to 171 are the selected Jacobian rows and row 172",
           "  is the normal-derivative row.",
           "* `leftRow i` is row `i` of a left inverse of the leading 172-by-172 block.",
           "* `borderValues` solves the leading block against column 172. -/",
           "namespace Brent.Paper2.Residual.ActualAnchor.PhysicalWitness", ""]
    for j in range(173):
        out.append(f"def minorCol{j} : Array Nat := {arr([aug[i][j] for i in range(173)])}")
    out.append("def minorCols : Array (Array Nat) := #[" +
               ",".join(f"minorCol{j}" for j in range(173)) + "]")
    out.append("")
    for i in range(172):
        out.append(f"def leftRow{i} : Array Nat := {arr(left[i])}")
    out.append("def leftRows : Array (Array Nat) := #[" +
               ",".join(f"leftRow{i}" for i in range(172)) + "]")
    out.append("")
    out.append(f"def borderValues : Array Nat := {arr(x)}")
    out.append("")
    out.append("end Brent.Paper2.Residual.ActualAnchor.PhysicalWitness")
    return "\n".join(out) + "\n"


def main():
    text = render(*compute())
    if "--check" in sys.argv[1:]:
        if OUT.read_text() != text:
            raise SystemExit(f"{OUT} is stale; rerun ci/physical_witness.py")
        print("Physical witness module is current.")
    else:
        OUT.write_text(text)
        print(f"Wrote {OUT}")


if __name__ == "__main__":
    main()
