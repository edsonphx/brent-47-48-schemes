#!/usr/bin/env python3
"""Exact rational diagnostics for mode-1 literal witnesses; not a Lean proof.

Input is the shared ambient generator's diagnostic JSON.  Each polynomial
is [[[six exponents], numerator, denominator], ...].  This independent
replay checks every mode-1 equality between those witnesses and measures the
actual Cartesian-product and concatenation sizes used by the new checker.
It never accepts external computation as a certificate in Lean.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import resource
import time


def load_poly(rows):
    result = {}
    previous_key = -1
    for powers, numerator, denominator in rows:
        assert len(powers) == 6 and all(isinstance(e, int) and 0 <= e < 64 for e in powers)
        key = sum(e * 64 ** i for i, e in enumerate(powers))
        assert key > previous_key, "input witness is not strictly key-sorted"
        previous_key = key
        coefficient = Fraction(numerator, denominator)
        assert coefficient, "zero coefficient in normalized witness"
        result[tuple(powers)] = coefficient
    return result


def multiply(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            e = tuple(ai + bi for ai, bi in zip(a, b))
            assert max(e) < 64, "base-64 key injectivity precondition exceeded"
            result[e] = result.get(e, Fraction(0)) + x * y
    return {e: q for e, q in result.items() if q}


def add_into(target, source):
    for e, q in source.items():
        target[e] = target.get(e, Fraction(0)) + q
        if not target[e]:
            del target[e]


def record_max(statistics, key, value, coordinate):
    old = statistics[key]
    if value > old["terms"]:
        statistics[key] = {"terms": value, "coordinate": list(coordinate)}


def profile(path):
    start = time.perf_counter()
    cpu_start = time.process_time()
    raw = json.loads(path.read_text())
    residuals = [[[load_poly(p) for p in row] for row in plane] for plane in raw["residuals"]]
    embedding = [[load_poly(p) for p in row] for row in raw["embeddings"][1]]
    denominator = load_poly(raw["emb_den"][1])
    pivots = [12, 0, 5, 13, 3, 7, 11, 1]
    maxima = {key: {"terms": -1, "coordinate": None} for key in [
        "lhs_cartesian", "rhs_product_cartesian", "rhs_product_normalized",
        "rhs_concatenated", "rhs_normalized", "subtraction_concatenated",
    ]}
    count = 0
    rhs_nonzero_products = 0
    skipped_zero_coefficients = 0
    row_results = []
    for j in range(16):
        row_max_concat = 0
        row_max_cartesian = 0
        row_max_residual = 0
        for i in range(16):
            for k in range(16):
                coordinate = (i, j, k)
                residual = residuals[i][j][k]
                lhs_cartesian = len(denominator) * len(residual)
                lhs = multiply(denominator, residual)
                record_max(maxima, "lhs_cartesian", lhs_cartesian, coordinate)
                rhs = {}
                concatenated = 0
                for a, p in enumerate(pivots):
                    coefficient = embedding[j][a]
                    if not coefficient:
                        skipped_zero_coefficients += 1
                        continue
                    r = residuals[i][p][k]
                    cartesian = len(coefficient) * len(r)
                    product = multiply(coefficient, r)
                    if product:
                        rhs_nonzero_products += 1
                    concatenated += len(product)
                    record_max(maxima, "rhs_product_cartesian", cartesian, (*coordinate, a))
                    record_max(maxima, "rhs_product_normalized", len(product), (*coordinate, a))
                    row_max_cartesian = max(row_max_cartesian, cartesian)
                    add_into(rhs, product)
                assert lhs == rhs, f"mode-1 identity failed at {coordinate}"
                record_max(maxima, "rhs_concatenated", concatenated, coordinate)
                record_max(maxima, "rhs_normalized", len(rhs), coordinate)
                record_max(maxima, "subtraction_concatenated", len(lhs) + len(rhs), coordinate)
                row_max_concat = max(row_max_concat, concatenated)
                row_max_residual = max(row_max_residual, len(residual))
                count += 1
        row_results.append({
            "j": j, "is_pivot": j in pivots,
            "embedding_nonzero_entries": sum(bool(p) for p in embedding[j]),
            "embedding_monomials": sum(len(p) for p in embedding[j]),
            "maximum_residual_terms": row_max_residual,
            "maximum_rhs_cartesian_terms": row_max_cartesian,
            "maximum_rhs_concatenated_terms": row_max_concat,
        })
    assert count == 4096
    usage = resource.getrusage(resource.RUSAGE_SELF)
    return {
        "scope": "exact rational replay of literal witnesses; no source-binding or Lean kernel claim",
        "witness_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "mode": 1,
        "identities_checked": count,
        "identities_passed": count,
        "coefficient_ring": "rational polynomial ring in six indeterminates",
        "sampling_used": False,
        "maximum_exponent_exclusive_bound": 64,
        "maxima": maxima,
        "rhs_nonzero_products": rhs_nonzero_products,
        "zero_embedding_products_skipped": skipped_zero_coefficients,
        "row_statistics": row_results,
        "measurement": {
            "python": platform.python_version(),
            "wall_seconds": round(time.perf_counter() - start, 6),
            "cpu_seconds": round(time.process_time() - cpu_start, 6),
            "peak_rss_kib_linux": usage.ru_maxrss,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness_json", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(profile(args.witness_json), indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
