#!/usr/bin/env python3
"""Exact rational diagnostic replay of the literal mode-0 certificates.

Input is the coordinator's ambient witness JSON. This profiler does not
certify that the JSON equals the original Lean expressions: the separate
Lean list-equality theorems must do that. Its output is performance and
coverage evidence, never a replacement for trusted kernel checking.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import resource
import time


Exponent = tuple[int, ...]
Poly = dict[Exponent, Fraction]


def decode(raw: list) -> Poly:
    out: Poly = {}
    for exponent, numerator, denominator in raw:
        exponent = tuple(exponent)
        if len(exponent) != 6 or min(exponent) < 0 or denominator <= 0:
            raise ValueError("Malformed polynomial witness")
        if exponent in out:
            raise ValueError("Witness repeats an exponent vector")
        coefficient = Fraction(numerator, denominator)
        if coefficient == 0:
            raise ValueError("Normalized witness contains a zero coefficient")
        out[exponent] = coefficient
    return out


def add_into(destination: Poly, source: Poly) -> None:
    for exponent, coefficient in source.items():
        destination[exponent] = destination.get(exponent, 0) + coefficient
        if destination[exponent] == 0:
            del destination[exponent]


def multiply(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for x, c in a.items():
        for y, d in b.items():
            exponent = tuple(xi + yi for xi, yi in zip(x, y))
            out[exponent] = out.get(exponent, 0) + c * d
            if out[exponent] == 0:
                del out[exponent]
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--memory-mib", type=int, default=2048)
    parser.add_argument("--cpu-seconds", type=int, default=120)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (args.memory_mib * 2**20,) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (args.cpu_seconds,) * 2)
    started_wall, started_cpu = time.perf_counter(), time.process_time()
    raw = json.loads(args.witnesses.read_text())
    residuals = [
        [[decode(p) for p in row] for row in plane] for plane in raw["residuals"]
    ]
    embedding = [[decode(p) for p in row] for row in raw["embeddings"][0]]
    denominator = decode(raw["emb_den"][0])
    pivots = raw["pivots"][0]
    assert len(residuals) == len(embedding) == 16 and len(pivots) == 8
    assert all(len(plane) == 16 and all(len(row) == 16 for row in plane) for plane in residuals)
    assert all(len(row) == 8 for row in embedding)
    assert len(set(pivots)) == 8
    for a, i in enumerate(pivots):
        assert all(embedding[i][b] == (denominator if a == b else {}) for b in range(8))
    maxima: dict[str, dict] = {}
    counts = dict(identities=0, zero_embedding_products=0, zero_residual_products=0,
                  nonzero_products=0, cartesian_pairs=0)

    def record(metric: str, value: int, coordinate: tuple[int, int, int]) -> None:
        if metric not in maxima or value > maxima[metric]["value"]:
            maxima[metric] = {"value": value, "coordinate": list(coordinate)}

    for i in range(16):
        for j in range(16):
            for k in range(16):
                coordinate = (i, j, k)
                lhs = multiply(denominator, residuals[i][j][k])
                rhs: Poly = {}
                rhs_terms = 0
                for a in range(8):
                    e, r = embedding[i][a], residuals[pivots[a]][j][k]
                    if not e:
                        counts["zero_embedding_products"] += 1
                        continue
                    if not r:
                        counts["zero_residual_products"] += 1
                        continue
                    counts["nonzero_products"] += 1
                    pairs = len(e) * len(r)
                    counts["cartesian_pairs"] += pairs
                    record("cartesian_product_terms", pairs, coordinate)
                    product = multiply(e, r)
                    record("normalized_product_terms", len(product), coordinate)
                    rhs_terms += len(product)
                    add_into(rhs, product)
                if lhs != rhs:
                    raise AssertionError(f"Mode-0 polynomial mismatch at {coordinate}")
                counts["identities"] += 1
                record("lhs_terms", len(lhs), coordinate)
                record("rhs_terms_before_sum_normalization", rhs_terms, coordinate)
                record("normalized_rhs_terms", len(rhs), coordinate)
                record("difference_terms_before_normalization", len(lhs) + len(rhs), coordinate)
    result = {
        "status": "exact_rational_diagnostic_only",
        "kernel_verified": False,
        "counts": counts,
        "maxima": maxima,
        "embedding_nonzero_by_row": [sum(bool(p) for p in row) for row in embedding],
        "embedding_monomials_by_row": [sum(map(len, row)) for row in embedding],
        "pivot_rows": pivots,
        "wall_seconds": time.perf_counter() - started_wall,
        "cpu_seconds": time.process_time() - started_cpu,
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "limits": {"address_space_mib": args.memory_mib, "cpu_seconds": args.cpu_seconds},
    }
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
