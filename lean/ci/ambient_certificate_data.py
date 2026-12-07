#!/usr/bin/env python3
"""Untrusted exact-rational witness producer for Ambient certificates.

This reads the original Lean scalar formula tables. Its output is candidate
data only: every used table and residual is subsequently bound to the original
Lean definition by a kernel-checked exact sparse-list equality. No Python
result is imported as a proof.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AMBIENT = ROOT / "lean/Brent/Paper2/Archive/Ambient"
OUT = AMBIENT / "Certificates"
ZERO = (0,) * 6


class Poly:
    def __init__(self, value=0):
        self.terms = ({e: Fraction(c) for e, c in value.items() if c}
                      if isinstance(value, dict) else
                      ({ZERO: Fraction(value)} if value else {}))

    def __add__(self, other):
        other = as_poly(other)
        terms = self.terms.copy()
        for e, c in other.terms.items():
            terms[e] = terms.get(e, 0) + c
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -c for e, c in self.terms.items()})

    def __sub__(self, other):
        return self + -as_poly(other)

    def __rsub__(self, other):
        return as_poly(other) + -self

    def __mul__(self, other):
        other = as_poly(other)
        terms = {}
        for a, x in self.terms.items():
            for b, y in other.terms.items():
                e = tuple(u + v for u, v in zip(a, b))
                terms[e] = terms.get(e, 0) + x * y
        return Poly(terms)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        p = Poly(1)
        for _ in range(n):
            p = p * self
        return p

    def __eq__(self, other):
        return self.terms == as_poly(other).terms


def as_poly(p):
    return p if isinstance(p, Poly) else Poly(p)


def variable(i):
    e = tuple(int(j == i) for j in range(6))
    return Poly({e: 1})


def expression(text, env=None):
    """Parse only the small arithmetic/table grammar used by these sources."""
    text = text.replace("![", "[").replace("^", "**")
    text = re.sub(r"\bt\s+(\d+)", r"t(\1)", text)
    node = ast.parse(text.strip(), mode="eval").body
    names = {"t": variable, "c": as_poly, **(env or {})}

    def read(n):
        if isinstance(n, ast.Constant) and isinstance(n.value, int):
            return n.value
        if isinstance(n, ast.Name):
            return names[n.id]
        if isinstance(n, ast.List):
            return [read(x) for x in n.elts]
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return -read(n.operand)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            assert n.func.id in ("c", "t") and len(n.args) == 1 and not n.keywords
            return names[n.func.id](read(n.args[0]))
        if isinstance(n, ast.BinOp):
            a, b = read(n.left), read(n.right)
            if isinstance(n.op, ast.Add): return a + b
            if isinstance(n.op, ast.Sub): return a - b
            if isinstance(n.op, ast.Mult): return a * b
            if isinstance(n.op, ast.Pow): return a ** b
            if isinstance(n.op, ast.Div):
                assert isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction))
                return Fraction(a) / Fraction(b)
        raise ValueError(f"Unsupported source syntax: {ast.dump(n)}")

    return read(node)


def definition(path, name):
    text = path.read_text()
    match = re.search(r"^def " + re.escape(name) + r"\b.*?:=", text, re.M)
    assert match, name
    body = text[match.end():]
    return re.split(r"\n(?:def |theorem |end |set_option |--)", body, maxsplit=1)[0].strip()


def table(path, name, env=None):
    body = definition(path, name)
    names = dict(env or {})
    while body.startswith("let "):
        m = re.match(r"let (\w+) := (.*?)(?:;|\n)", body)
        assert m, body[:100]
        names[m[1]] = expression(m[2], names)
        body = body[m.end():].strip()
    return expression(body, names)


def build_data():
    lines_path, outer_path = AMBIENT / "Lines.lean", AMBIENT / "Outer.lean"
    t = [variable(i) for i in range(6)]
    lines = {(m, side): table(lines_path, f"l{m}{side}",
                             {"x": t[2 * m], "y": t[2 * m + 1]})
             for m in range(3) for side in range(2)}
    lines = {key: [[as_poly(p) for p in row] for row in value]
             for key, value in lines.items()}
    ids = table(outer_path, "lineIds")
    const = table(outer_path, "constants")
    factors = table(outer_path, "weightFactors")
    excluded = table(outer_path, "weightExcluded")
    numer = table(outer_path, "weightNumer")
    weights = []
    for q in range(32):
        p = as_poly(numer[q])
        for r in range(9):
            if r not in excluded[q]: p = p * factors[r]
        weights.append(p)
    weight_den = Poly(1)
    for factor in factors: weight_den = weight_den * factor
    out_den = [t[1] * t[2], t[3] * t[4], t[5] * t[0] * weight_den]
    denominator = out_den[0] * out_den[1] * out_den[2]
    outer = []
    for q in range(32):
        modes = []
        for m in range(3):
            row = []
            for i in range(16):
                a, b = divmod(i, 4)
                if m == 0:
                    p = lines[0, 0][ids[q][0]][a] * lines[1, 1][ids[q][1]][b]
                elif m == 1:
                    p = lines[1, 0][ids[q][2]][a] * lines[2, 1][ids[q][3]][b]
                else:
                    p = lines[0, 1][ids[q][5]][a] * lines[2, 0][ids[q][4]][b] * weights[q]
                row.append(const[q][m] * p)
            modes.append(row)
        outer.append(modes)
    embeddings = [table(AMBIENT / f"Embedding{m}.lean", f"embedding{m}") for m in range(3)]
    embeddings = [[[as_poly(p) for p in row] for row in mode] for mode in embeddings]
    emb_den = table(AMBIENT / "Embedding.lean", "embDen")
    pivots = table(AMBIENT / "Embedding.lean", "pivots")
    residuals = []
    pairs = [[[outer[q][0][i] * outer[q][1][j] for j in range(16)]
              for i in range(16)] for q in range(32)]
    max_sum_terms, max_product_terms = 0, 0
    for i in range(16):
        plane = []
        for j in range(16):
            row = []
            for k in range(16):
                p = denominator * (4 if i % 4 == j // 4 and i // 4 == k // 4 and j % 4 == k % 4 else 0)
                total = 0
                for q in range(32):
                    max_product_terms = max(max_product_terms, len(pairs[q][i][j].terms) * len(outer[q][2][k].terms))
                    v = pairs[q][i][j] * outer[q][2][k]
                    total += len(v.terms)
                    p = p - v
                max_sum_terms = max(max_sum_terms, total)
                row.append(p)
            plane.append(row)
        residuals.append(plane)
    return dict(outer=outer, denominator=denominator, embeddings=embeddings,
                emb_den=emb_den, pivots=pivots, residuals=residuals, pairs=pairs,
                max_sum_terms=max_sum_terms, max_product_terms=max_product_terms)


def key(e): return sum(a * 64 ** i for i, a in enumerate(e))


def lean_poly(p):
    terms = []
    for e, c in sorted(as_poly(p).terms.items(), key=lambda item: key(item[0])):
        assert all(x < 64 for x in e), "generator requires collision-free source exponents"
        q = str(c.numerator) if c.denominator == 1 else f"({c.numerator}/{c.denominator})"
        terms.append("(![" + ",".join(map(str, e)) + "]," + q + ")")
    return "[" + ",".join(terms) + "]"


def vector(values): return "![" + ",".join(values) + "]"


def header(imports, comment):
    return "".join(f"import {i}\n" for i in imports) + f"\n/-! {comment} Generated by lean/ci/ambient_certificate_data.py. -/\nnamespace Brent.Paper2.Archive.AmbientChart.Certificates\nopen SparseRat SparsePullback\nopen scoped AmbientChart\n\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"


END = "\nend Brent.Paper2.Archive.AmbientChart.Certificates\n"
PREFIX = "Brent.Paper2.Archive.Ambient.Certificates"


def generate(data):
    files = {}
    emb = header([PREFIX + ".Arithmetic", "Brent.Paper2.Archive.Ambient.Embedding"],
                 "Exact original embedding lists, with one closed equality per entry.")
    emb += "def embDenPoly : Fin 3 → S := " + vector([lean_poly(p) for p in data["emb_den"]]) + "\n\n"
    emb += "def embPoly : Fin 3 → Fin 16 → Fin 8 → S :=\n  " + vector([vector([vector([lean_poly(p) for p in row]) for row in mode]) for mode in data["embeddings"]]) + "\n\n"
    for m in range(3):
        emb += f"private theorem embDen_eq_{m} : embDen {m} = embDenPoly {m} := by decide +kernel\n"
        for i in range(16):
            for a in range(8):
                emb += f"private theorem emb_eq_{m}_{i}_{a} : emb {m} {i} {a} = embPoly {m} {i} {a} := by decide +kernel\n"
    emb += "\ntheorem embDen_eq (m : Fin 3) : embDen m = embDenPoly m := by\n  fin_cases m\n"
    for m in range(3): emb += f"  · exact embDen_eq_{m}\n"
    emb += "\ntheorem emb_eq (m : Fin 3) (i : Fin 16) (a : Fin 8) : emb m i a = embPoly m i a := by\n  fin_cases m <;> fin_cases i <;> fin_cases a\n"
    for m in range(3):
        for i in range(16):
            for a in range(8): emb += f"  · exact emb_eq_{m}_{i}_{a}\n"
    files[OUT / "Data.lean"] = emb + END

    # Each q's table is an independent compilation unit, not a single global decision.
    for q in range(32):
        source = header([PREFIX + ".Arithmetic", "Brent.Paper2.Archive.Ambient.Outer"],
                        f"Exact exterior factor witnesses for source term {q}.")
        source += f"def outerPoly{q} : Fin 3 → Fin 16 → S :=\n  " + vector([vector([lean_poly(p) for p in row]) for row in data["outer"][q]]) + "\n\n"
        for m in range(3):
            for i in range(16):
                source += f"private theorem outer_eq_{q}_{m}_{i} : outer {q} {m} {i} = outerPoly{q} {m} {i} := by decide +kernel\n"
        source += f"\ntheorem outer_eq{q} (m : Fin 3) (i : Fin 16) : outer {q} m i = outerPoly{q} m i := by\n  fin_cases m <;> fin_cases i\n"
        for m in range(3):
            for i in range(16): source += f"  · exact outer_eq_{q}_{m}_{i}\n"
        files[OUT / "Outer" / f"Term{q:02}.lean"] = source + END
    outer = header([PREFIX + ".Data"] + [PREFIX + f".Outer.Term{q:02}" for q in range(32)],
                   "Shared exact exterior witnesses; source formulas are evaluated once per factor.")
    outer += "def outerPoly : Fin 32 → Fin 3 → Fin 16 → S :=\n  " + vector([f"outerPoly{q}" for q in range(32)]) + "\n\n"
    outer += "theorem outer_eq (q : Fin 32) (m : Fin 3) (i : Fin 16) : outer q m i = outerPoly q m i := by\n  fin_cases q\n"
    for q in range(32): outer += f"  · exact outer_eq{q} m i\n"
    outer += "\ndef denominatorPoly : S := " + lean_poly(data["denominator"]) + "\n"
    # denominator belongs to Residual, not Outer; its proof is in ResidualFormula.
    files[OUT / "Outer.lean"] = outer + END
    formula = header([PREFIX + ".Outer", "Brent.Paper2.Archive.Ambient.Residual"],
                     "Exact residual formula over shared exterior literals.")
    formula += "theorem denominator_eq : denominator = denominatorPoly := by decide +kernel\n\n"
    formula += "def residualFormula (i j k : Fin 16) : S :=\n  subEq (mulEq denominatorPoly (tensorEntry i j k))\n    (normalEq (sumFin fun q : Fin 32 =>\n      mulEq (mulEq (outerPoly q 0 i) (outerPoly q 1 j)) (outerPoly q 2 k)))\n\n"
    formula += "theorem residual_formula (i j k : Fin 16) : residual i j k = residualFormula i j k := by\n  simp only [residual, residualFormula, normalEq_eq, subEq_eq, mulEq_eq,\n    denominator_eq, outer_eq]\n"
    files[OUT / "ResidualFormula.lean"] = formula + END

    # Sixteen residual coordinates per independently schedulable proof module.
    for i in range(16):
        for j in range(16):
            literal = header([PREFIX + ".Arithmetic"],
                             f"Literal residual candidate data ({i},{j},k); no proof import.")
            literal += f"def residualPoly_{i}_{j} : Fin 16 → S :=\n  " + vector([lean_poly(p) for p in data["residuals"][i][j]]) + "\n"
            files[OUT / "ResidualData" / f"Row{i:02}_{j:02}.lean"] = literal + END
            source = header([PREFIX + ".ResidualFormula", PREFIX + f".ResidualData.Row{i:02}_{j:02}"],
                            f"Residual witnesses ({i},{j},k); sixteen independent exact equalities.")
            for k in range(16):
                source += f"private theorem computed_{i}_{j}_{k} : residualFormula {i} {j} {k} = residualPoly_{i}_{j} {k} := by decide +kernel\n"
            source += f"\ntheorem residual_eq_{i}_{j} (k : Fin 16) : residual {i} {j} k = residualPoly_{i}_{j} k := by\n  rw [residual_formula]\n  fin_cases k\n"
            for k in range(16): source += f"  · exact computed_{i}_{j}_{k}\n"
            files[OUT / "Residual" / f"Row{i:02}_{j:02}.lean"] = source + END
        literal = header([PREFIX + f".ResidualData.Row{i:02}_{j:02}" for j in range(16)],
                         f"Literal residual candidate plane {i}; no source-binding proof import.")
        literal += f"def residualPoly{i} : Fin 16 → Fin 16 → S := " + vector([f"residualPoly_{i}_{j}" for j in range(16)]) + "\n"
        files[OUT / "ResidualData" / f"Plane{i:02}.lean"] = literal + END
        source = header([PREFIX + f".ResidualData.Plane{i:02}"] + [PREFIX + f".Residual.Row{i:02}_{j:02}" for j in range(16)],
                        f"Exact residual plane {i} assembly; no arithmetic computation.")
        source += f"theorem residual_eq{i} (j k : Fin 16) : residual {i} j k = residualPoly{i} j k := by\n  fin_cases j\n"
        for j in range(16): source += f"  · exact residual_eq_{i}_{j} k\n"
        files[OUT / "Residual" / f"Plane{i:02}.lean"] = source + END
    literal = header([PREFIX + f".ResidualData.Plane{i:02}" for i in range(16)],
                     "Shared literal residual data. Exact bindings are in Certificates.Residual;\nclosed flattening computations can be scheduled without importing the archive parser.")
    literal += "def residualPoly : Fin 16 → Fin 16 → Fin 16 → S := " + vector([f"residualPoly{i}" for i in range(16)]) + "\n"
    files[OUT / "ResidualData.lean"] = literal + END
    source = header([PREFIX + ".ResidualData"] + [PREFIX + f".Residual.Plane{i:02}" for i in range(16)],
                    "Shared exact residual certificate interface for Flatten and Projected.\nThis states sparse-list equality, not only equality of polynomial denotations.")
    source += "theorem residual_eq (i j k : Fin 16) : residual i j k = residualPoly i j k := by\n  fin_cases i\n"
    for i in range(16): source += f"  · exact residual_eq{i} j k\n"
    source += "\ntheorem residual_denote_eq (i j k : Fin 16) : denote (residual i j k) = denote (residualPoly i j k) :=\n  congrArg denote (residual_eq i j k)\n"
    files[OUT / "Residual.lean"] = source + END
    return files


def serial(p):
    if isinstance(p, Poly):
        return [[list(e), c.numerator, c.denominator] for e, c in sorted(p.terms.items(), key=lambda x: key(x[0]))]
    if isinstance(p, list): return [serial(x) for x in p]
    return p


def generate_canonical():
    """Emit cheap support certificates shared by all three structural pivots.

    This function emits Lean source only; it does not run a checker. The
    adjacent-key predicates must be accepted by the kernel when compiled.
    """
    files = {}
    for i in range(16):
        for j in range(16):
            text = header([PREFIX + ".Canonical.Core", PREFIX + f".ResidualData.Row{i:02}_{j:02}"],
                          f"Linear adjacent-key certificates for residual support ({i},{j},k).")
            for k in range(16):
                text += f"private theorem keyChain_{i}_{j}_{k} :\n    ((residualPoly_{i}_{j} {k}).map (fun t => key t.1)).IsChain (· < ·) := by decide +kernel\n\n"
            text += f"theorem residual_collisionFree_{i}_{j} (k : Fin 16) :\n    Canonical.CollisionFree (residualPoly_{i}_{j} k) := by\n  fin_cases k\n"
            for k in range(16):
                text += f"  · exact Canonical.collisionFree_of_keyChain _ keyChain_{i}_{j}_{k}\n"
            files[OUT / "ResidualCanonical" / f"Row{i:02}_{j:02}.lean"] = text + END
        text = header([PREFIX + f".ResidualData.Plane{i:02}"] + [PREFIX + f".ResidualCanonical.Row{i:02}_{j:02}" for j in range(16)],
                      f"Residual support certificates for plane {i}.")
        text += f"theorem residual_collisionFree{i} (j k : Fin 16) :\n    Canonical.CollisionFree (residualPoly{i} j k) := by\n  fin_cases j\n"
        for j in range(16): text += f"  · exact residual_collisionFree_{i}_{j} k\n"
        files[OUT / "ResidualCanonical" / f"Plane{i:02}.lean"] = text + END
    text = header([PREFIX + ".ResidualData"] + [PREFIX + f".ResidualCanonical.Plane{i:02}" for i in range(16)],
                  "Reusable collision-free support theorem for every residual literal.\nThese certificates inspect adjacent keys only; they never multiply polynomials.")
    text += "theorem residual_collisionFree (i j k : Fin 16) :\n    Canonical.CollisionFree (residualPoly i j k) := by\n  fin_cases i\n"
    for i in range(16): text += f"  · exact residual_collisionFree{i} j k\n"
    files[OUT / "ResidualCanonical.lean"] = text + END
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--json", type=Path, help="write optional untrusted benchmark data")
    args = parser.parse_args()
    start = time.monotonic()
    data = build_data()
    files = generate(data)
    files.update(generate_canonical())
    for path, text in files.items():
        if args.check:
            assert path.read_text() == text, f"stale certificate: {path}"
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps({k: serial(v) for k, v in data.items()}, separators=(",", ":")))
    all_residuals = [p for plane in data["residuals"] for row in plane for p in row]
    print(json.dumps(dict(files=len(files), residual_coordinates=len(all_residuals),
        residual_terms=sum(len(p.terms) for p in all_residuals),
        zero_residuals=sum(not p.terms for p in all_residuals),
        largest_residual=max(len(p.terms) for p in all_residuals),
        largest_residual_product=data["max_product_terms"],
        largest_residual_sum=data["max_sum_terms"],
        seconds=round(time.monotonic()-start, 3)), indent=2))


if __name__ == "__main__": main()
