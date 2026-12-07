#!/usr/bin/env python3
"""Regenerate the physical witness facade and its 44 literal-data leaves.

The witness is untrusted. It contains the 173x173 augmented physical minor
modulo 3943 (column-major), a left inverse of its leading 172x172 block, and a
solution of the bordered column. Lean checks every number in the kernel:
the minor entries against the definitions in ActualAnchorPhysical, the left
inverse against the minor, and the bordered solve plus the Schur scalar.

Pure Python, no third-party packages. Run from lean/:
    python3 ci/physical_witness.py            # rewrite all 45 witness modules
    python3 ci/physical_witness.py --check    # check every output and declaration
"""

import ast
import re
import sys
from pathlib import Path

P = 3943
ROOT = Path(__file__).resolve().parent.parent
RESIDUAL = ROOT / "Brent/Paper2/Residual"
OUT = RESIDUAL / "ActualAnchorPhysicalWitness.lean"
WITNESS_NAMESPACE = "Brent.Paper2.Residual.ActualAnchor.PhysicalWitness"
COLUMN_DIR = RESIDUAL / "ActualAnchorPhysicalWitnessColumns"
ROW_DIR = RESIDUAL / "ActualAnchorPhysicalWitnessInverseRows"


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


def declarations(text):
    start = f"namespace {WITNESS_NAMESPACE}\n"
    end = f"end {WITNESS_NAMESPACE}\n"
    if text.count(start) != 1 or not text.endswith(end):
        raise SystemExit("Unexpected physical witness namespace layout")
    body = text.split(start, 1)[1][:-len(end)]
    result = []
    for line in body.splitlines():
        if not line:
            continue
        match = re.fullmatch(
            r"def ([A-Za-z_][A-Za-z0-9_]*) : (Array Nat|Array \(Array Nat\)) := .+",
            line,
        )
        if match is None:
            raise SystemExit(f"Unexpected witness declaration line: {line[:120]}")
        result.append((match[1], line))
    return result


def validate_inventory(canonical, outputs):
    expected = declarations(canonical)
    expected_names = (
        [f"minorCol{j}" for j in range(173)]
        + ["minorCols"]
        + [f"leftRow{i}" for i in range(172)]
        + ["leftRows", "borderValues"]
    )
    if [name for name, _ in expected] != expected_names:
        raise SystemExit("Canonical witness declaration inventory changed")
    actual = [item for text in outputs.values() for item in declarations(text)]
    actual_names = [name for name, _ in actual]
    if (len(actual) != 348 or len(set(actual_names)) != 348
            or dict(actual) != dict(expected)):
        raise SystemExit("Partition changed an original witness declaration")


def partition(canonical):
    items = declarations(canonical)
    lines = dict(items)
    if len(lines) != len(items):
        raise SystemExit("Duplicate canonical witness declaration")
    start = f"namespace {WITNESS_NAMESPACE}\n"
    end = f"end {WITNESS_NAMESPACE}\n"
    preamble = canonical.split(start, 1)[0]
    outputs = {}
    imports = []
    families = (
        ("minor columns", COLUMN_DIR, "Columns", "minorCol", 173),
        ("inverse rows", ROW_DIR, "Rows", "leftRow", 172),
    )
    for kind, directory, filename, declaration, count in families:
        for first in range(0, count, 8):
            last = min(first + 8, count) - 1
            path = directory / f"{filename}{first:03d}To{last:03d}.lean"
            chunk = [lines[f"{declaration}{i}"] for i in range(first, last + 1)]
            outputs[path] = (
                f"/-! Original physical witness {kind}, generated by "
                "ci/physical_witness.py.\n"
                "The literal declarations keep their original names and bodies. -/\n"
                + start + "\n" + "\n".join(chunk) + "\n\n" + end
            )
            module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            imports.append(f"import {module}")
    aggregates = [lines[name] for name in ("minorCols", "leftRows", "borderValues")]
    outputs[OUT] = (
        "\n".join(imports) + "\n\n" + preamble + start + "\n"
        + "\n\n".join(aggregates) + "\n\n" + end
    )
    validate_inventory(canonical, outputs)
    return outputs


def check_owned_files(outputs):
    actual = set()
    if OUT.is_symlink():
        raise SystemExit(f"Refusing symbolic-link output: {OUT}")
    if OUT.exists():
        if not OUT.is_file():
            raise SystemExit(f"Expected a regular witness facade: {OUT}")
        actual.add(OUT)
    for directory in (COLUMN_DIR, ROW_DIR):
        if directory.is_symlink():
            raise SystemExit(f"Refusing symbolic-link directory: {directory}")
        if not directory.exists():
            continue
        if not directory.is_dir():
            raise SystemExit(f"Expected a witness output directory: {directory}")
        for path in directory.rglob("*"):
            if path.is_symlink():
                raise SystemExit(f"Refusing symbolic-link output: {path}")
            if path.is_file():
                actual.add(path)
            elif not path.is_dir():
                raise SystemExit(f"Unexpected witness output object: {path}")
    unexpected = sorted(str(path.relative_to(ROOT)) for path in actual - set(outputs))
    if unexpected:
        raise SystemExit("Unexpected owned witness files:\n" + "\n".join(unexpected))


def main():
    args = sys.argv[1:]
    if args not in ([], ["--check"]):
        raise SystemExit("Usage: python3 ci/physical_witness.py [--check]")
    canonical = render(*compute())
    outputs = partition(canonical)
    check_owned_files(outputs)
    if args == ["--check"]:
        actual = {}
        problems = []
        for path, expected in outputs.items():
            if not path.is_file():
                problems.append(f"Missing: {path.relative_to(ROOT)}")
                continue
            data = path.read_bytes()
            if data != expected.encode("utf-8"):
                problems.append(f"Stale: {path.relative_to(ROOT)}")
                continue
            actual[path] = data.decode("utf-8")
        if problems:
            raise SystemExit("\n".join(problems))
        validate_inventory(canonical, actual)
        print(f"Physical witness family is current ({len(outputs)} files, 348 declarations).")
    else:
        for path, text in outputs.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode("utf-8"))
        print(f"Wrote {len(outputs)} physical witness modules.")


if __name__ == "__main__":
    main()
