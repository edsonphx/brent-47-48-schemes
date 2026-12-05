#!/usr/bin/env python3
"""Generate untrusted literal candidates for the projected ambient basis.

The generated Lean files prove every value against the unchanged definitions
using eq_of_tableExponents and kernel_rfl. This program is not part of Lean's
trusted computing base. It reads the small expression tables from Lines,
Outer and Embedding rather than maintaining a second hand-copied catalogue.
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
AMBIENT = ROOT / "lean/Brent/Paper2/Archive/Ambient"
ZERO = (0, 0, 0, 0, 0, 0)


def key(exp: tuple[int, ...]) -> int:
    return sum(x * 64**i for i, x in enumerate(exp))


def normal(terms):
    """SparseRat.collapse after stable sort, including possible key collisions."""
    result = []
    for exp, coefficient in reversed(sorted(terms, key=lambda term: key(term[0]))):
        if coefficient == 0:
            continue
        if result and result[-1][0] == exp:
            coefficient += result.pop()[1]
            if coefficient:
                result.append((exp, coefficient))
        else:
            result.append((exp, coefficient))
    return tuple(reversed(result))


@dataclass(frozen=True)
class Poly:
    terms: tuple

    @staticmethod
    def constant(value):
        q = Fraction(value)
        return Poly(((ZERO, q),)) if q else Poly(())

    @staticmethod
    def variable(index: int):
        return Poly(((tuple(int(i == index) for i in range(6)), Fraction(1)),))

    def __add__(self, other):
        other = as_poly(other)
        return Poly(normal(self.terms + other.terms))

    __radd__ = __add__

    def __neg__(self):
        # SparseRat.neg retains the existing order.
        return Poly(tuple((e, -q) for e, q in self.terms))

    def __sub__(self, other):
        return self + -as_poly(other)

    def __rsub__(self, other):
        return as_poly(other) + -self

    def __mul__(self, other):
        other = as_poly(other)
        return Poly(normal(
            (tuple(a + b for a, b in zip(e, f)), q * r)
            for e, q in self.terms for f, r in other.terms))

    __rmul__ = __mul__

    def __pow__(self, exponent: int):
        value = Poly.constant(1)
        for _ in range(exponent):
            value = value * self
        return value

    def scalar(self) -> Fraction:
        if not self.terms:
            return Fraction(0)
        if len(self.terms) != 1 or self.terms[0][0] != ZERO:
            raise ValueError("expected a rational constant")
        return self.terms[0][1]

    def json(self):
        return [{"exp": list(e), "num": q.numerator, "den": q.denominator}
                for e, q in self.terms]

    @classmethod
    def from_json(cls, value):
        return cls(tuple((tuple(t["exp"]), Fraction(t["num"], t["den"])) for t in value))


def as_poly(value):
    return value if isinstance(value, Poly) else Poly.constant(value)


def product(values):
    result = Poly.constant(1)
    for value in reversed(values):
        result = value * result
    return result


def body(source: Path, name: str) -> str:
    text = source.read_text(encoding="utf-8")
    match = re.search(r"^def " + re.escape(name) + r"\b.*?:=\s*(.*?)(?=^\s*(?:def |theorem |set_option |end )|\Z)",
                      text, re.M | re.S)
    if not match:
        raise ValueError(f"definition not found: {source}:{name}")
    return match.group(1).strip()


def integer_table(source: Path, name: str):
    return ast.literal_eval(body(source, name).replace("![", "["))


class ExpressionParser:
    """Small closed parser for the exact table-expression syntax, never eval()."""
    def __init__(self, text: str, variables: dict[str, Any] | None = None):
        token = re.compile(r"\s*(\d+|[A-Za-z_]\w*|[!+\-*/^()[\],])")
        self.tokens = []
        position = 0
        while position < len(text):
            if not text[position:].strip():
                break
            match = token.match(text, position)
            if not match:
                raise ValueError(f"unsupported syntax at {text[position:position+40]!r}")
            self.tokens.append(match.group(1))
            position = match.end()
        self.position = 0
        self.variables = variables or {}

    def peek(self):
        return self.tokens[self.position] if self.position < len(self.tokens) else None

    def take(self, expected=None):
        got = self.peek()
        if expected is not None and got != expected:
            raise ValueError(f"expected {expected!r}, got {got!r}")
        if got is None:
            raise ValueError("unexpected end")
        self.position += 1
        return got

    def atom(self):
        token = self.take()
        if token == "!":
            token = self.take("[")
        if token == "[":
            result = []
            if self.peek() != "]":
                while True:
                    result.append(self.expression())
                    if self.peek() != ",":
                        break
                    self.take(",")
            self.take("]")
            return result
        if token == "(":
            value = self.expression()
            self.take(")")
            return value
        if token == "-":
            return -self.atom()
        if token.isdigit():
            return Poly.constant(int(token))
        if token == "t":
            return Poly.variable(int(self.take()))
        if token == "c":
            return Poly.constant(self.atom().scalar())
        if token in self.variables:
            return self.variables[token]
        raise ValueError(f"unknown symbol {token!r}")

    def expression(self, minimum=0):
        left = self.atom()
        priorities = {"+": 1, "-": 1, "*": 2, "/": 2, "^": 3}
        while self.peek() in priorities and priorities[self.peek()] >= minimum:
            op = self.take()
            right = self.expression(priorities[op] + (0 if op == "^" else 1))
            if op == "+":
                left = left + right
            elif op == "-":
                left = left - right
            elif op == "*":
                left = left * right
            elif op == "/":
                left = Poly.constant(left.scalar() / right.scalar())
            else:
                exponent = right.scalar()
                if exponent.denominator != 1 or exponent < 0:
                    raise ValueError("non-natural exponent")
                left = left ** int(exponent)
        return left

    def parse(self):
        result = self.expression()
        if self.peek() is not None:
            raise ValueError(f"trailing token {self.peek()!r}")
        return result


def load_basis():
    line_file = AMBIENT / "Lines.lean"
    outer_file = AMBIENT / "Outer.lean"
    line0, line1 = [], []
    for mode in range(3):
        variables = {"x": Poly.variable(2*mode), "y": Poly.variable(2*mode+1)}
        line0.append(ExpressionParser(body(line_file, f"l{mode}0"), variables).parse())
        line1.append(ExpressionParser(body(line_file, f"l{mode}1"), variables).parse())
    ids = integer_table(outer_file, "lineIds")
    constants = [[p.scalar() for p in row] for row in
                 ExpressionParser(body(outer_file, "constants")).parse()]
    weights = ExpressionParser(body(outer_file, "weightFactors")).parse()
    excluded = integer_table(outer_file, "weightExcluded")
    numerators = ExpressionParser(body(outer_file, "weightNumer")).parse()
    weight_den = product(weights)
    variables = {"weightDen": weight_den}
    out_den = ExpressionParser(body(outer_file, "outDen"), variables).parse()
    denominator = out_den[0] * out_den[1] * out_den[2]
    pivots = integer_table(AMBIENT / "Embedding.lean", "pivots")
    outer = []
    for q in range(32):
        cleared = numerators[q] * product([p for i, p in enumerate(weights) if i not in excluded[q]])
        modes = []
        for mode in range(3):
            values = []
            for pivot in pivots[mode]:
                a, b = divmod(pivot, 4)
                if mode == 0:
                    value = line0[0][ids[q][0]][a] * line1[1][ids[q][1]][b]
                elif mode == 1:
                    value = line0[1][ids[q][2]][a] * line1[2][ids[q][3]][b]
                else:
                    value = line1[0][ids[q][5]][a] * line0[2][ids[q][4]][b] * cleared
                values.append(Poly.constant(constants[q][mode]) * value)
            modes.append(values)
        outer.append(modes)
    return denominator, outer, pivots


def lean_poly(value: Poly, indent="  ") -> str:
    if not value.terms:
        return "[]"
    rows = []
    for exponent, coefficient in value.terms:
        fraction = str(coefficient.numerator)
        if coefficient.denominator != 1:
            fraction += f"/{coefficient.denominator}"
        rows.append(f"(fun i => ([{','.join(map(str, exponent))}] : List Nat).getD i.val 0, ({fraction} : Rat))")
    return "[\n" + indent + (",\n" + indent).join(rows) + "]"


def source_files(denominator, outer):
    header = """import Brent.Paper2.Archive.Ambient.Residual
import Brent.Paper2.Archive.SparseExponentTable

/-! Generated literal candidates. Bindings in the sibling modules connect
every entry to the unchanged ambient definitions. The generator is untrusted.
Regenerate with: python3 lean/ci/generate_projected_basis.py
-/
namespace Brent.Paper2.Archive.AmbientChart.ProjectedBasis
open SparseRat

"""
    values = [header, "def denominatorValue : S :=\n  " + lean_poly(denominator) + "\n\n"]
    for mode in range(3):
        for q in range(32):
            entries = ",\n    ".join(lean_poly(outer[q][mode][a], "      ") for a in range(8))
            values.append(f"def outer{mode}_{q:02d} (a : Fin 8) : S :=\n  ![{entries}] a\n\n")
        names = ",".join(f"outer{mode}_{q:02d}" for q in range(32))
        values.append(f"def outerMode{mode} (q : Fin 32) (a : Fin 8) : S :=\n  ![{names}] q a\n\n")
    values.append("def outerValue (q : Fin 32) (m : Fin 3) (a : Fin 8) : S :=\n"
                  "  ![outerMode0,outerMode1,outerMode2] m q a\n\n"
                  "end Brent.Paper2.Archive.AmbientChart.ProjectedBasis\n")
    files = {"ProjectedBasis/Values.lean": "".join(values)}
    for mode in range(3):
        parts = ["""import Brent.Paper2.Archive.Ambient.ProjectedBasis.Values
import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

namespace Brent.Paper2.Archive.AmbientChart.ProjectedBasis
open SparseRat
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

"""]
        for q in range(32):
            parts.append(f"""private theorem outer{mode}_{q:02d}_binding (a : Fin 8) :
    outer {q} {mode} (pivots {mode} a) = outer{mode}_{q:02d} a := by
  fin_cases a <;> apply eq_of_tableExponents <;> kernel_rfl

""")
        parts.append(f"theorem outerMode{mode}_binding (q : Fin 32) (a : Fin 8) :\n"
                     f"    outer q {mode} (pivots {mode} a) = outerMode{mode} q a := by\n  fin_cases q\n")
        parts.extend(f"  · exact outer{mode}_{q:02d}_binding a\n" for q in range(32))
        parts.append("\nend Brent.Paper2.Archive.AmbientChart.ProjectedBasis\n")
        files[f"ProjectedBasis/Bindings{mode}.lean"] = "".join(parts)
    files["ProjectedBasis.lean"] = """import Brent.Paper2.Archive.Ambient.ProjectedBasis.Bindings0
import Brent.Paper2.Archive.Ambient.ProjectedBasis.Bindings1
import Brent.Paper2.Archive.Ambient.ProjectedBasis.Bindings2

/-! Opaque equality certificates let all 512 projected checks reuse the
common denominator and projected outer entries without reconstructing them.
All original ambient definitions remain unchanged. -/
namespace Brent.Paper2.Archive.AmbientChart.ProjectedBasis
open SparseRat
set_option Elab.async false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem denominator_binding : denominator = denominatorValue := by
  apply eq_of_tableExponents
  kernel_rfl

theorem outer_binding (q : Fin 32) (m : Fin 3) (a : Fin 8) :
    outer q m (pivots m a) = outerValue q m a := by
  fin_cases m
  · exact outerMode0_binding q a
  · exact outerMode1_binding q a
  · exact outerMode2_binding q a

end Brent.Paper2.Archive.AmbientChart.ProjectedBasis
"""
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare candidates without writing Lean")
    parser.add_argument("--json", type=Path, help="also export candidate values for residual generation")
    args = parser.parse_args()
    denominator, outer, pivots = load_basis()
    files = source_files(denominator, outer)
    for relative, content in files.items():
        path = AMBIENT / relative
        if args.check:
            if not path.exists() or path.read_text(encoding="utf-8") != content:
                raise SystemExit(f"generated file mismatch: {path.relative_to(ROOT)}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
    input_hashes = {name: hashlib.sha256((AMBIENT/name).read_bytes()).hexdigest()
                    for name in ("Lines.lean", "Outer.lean", "Embedding.lean", "Residual.lean")}
    record = {
        "schema": 1, "trust": "untrusted candidates; requires Lean kernel binding",
        "input_sha256": input_hashes, "denominator": denominator.json(),
        "outer": [[[p.json() for p in row] for row in modes] for modes in outer],
        "pivots": pivots,
    }
    if args.json:
        args.json.write_text(json.dumps(record, separators=(",", ":")) + "\n", encoding="utf-8")
    polynomials = [p for modes in outer for row in modes for p in row]
    print(json.dumps({
        "generated_files": len(files), "denominator_terms": len(denominator.terms),
        "outer_entries": len(polynomials), "outer_nonzero": sum(bool(p.terms) for p in polynomials),
        "outer_terms": sum(len(p.terms) for p in polynomials),
        "outer_max_terms": max(len(p.terms) for p in polynomials),
        "lean_bytes": sum(len(s.encode()) for s in files.values()),
        "mode": "check" if args.check else "generate",
    }, sort_keys=True))


if __name__ == "__main__":
    main()
