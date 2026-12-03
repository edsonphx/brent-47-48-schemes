#!/usr/bin/env python3
"""Exact rational mode-2 replay and workload sizing for generated witnesses.

This is independent computational evidence, not a Lean proof. The residual
and embedding source bindings still require their kernel certificates. Input
is the JSON emitted by the shared ambient witness generator.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import resource
import time


Exponent = tuple[int, ...]
Polynomial = dict[Exponent, Fraction]


def polynomial(rows: list) -> Polynomial:
    result = {}
    keys = []
    for exponents, numerator, denominator in rows:
        assert len(exponents) == 6 and all(isinstance(x, int) and x >= 0 for x in exponents)
        assert isinstance(numerator, int) and isinstance(denominator, int) and denominator > 0
        exponent = tuple(exponents)
        coefficient = Fraction(numerator, denominator)
        assert coefficient and exponent not in result
        result[exponent] = coefficient
        keys.append(sum(value * 64**index for index, value in enumerate(exponent)))
    assert keys == sorted(keys) and len(keys) == len(set(keys))
    return result


def multiply(left: Polynomial, right: Polynomial) -> Polynomial:
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            exponent = tuple(i + j for i, j in zip(a, b))
            result[exponent] = result.get(exponent, Fraction(0)) + x * y
    return {exponent: value for exponent, value in result.items() if value}


def add_into(total: Polynomial, summand: Polynomial) -> None:
    for exponent, coefficient in summand.items():
        value = total.get(exponent, Fraction(0)) + coefficient
        if value:
            total[exponent] = value
        else:
            total.pop(exponent, None)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness_json", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--memory-mib", type=int, default=2048)
    parser.add_argument("--cpu-seconds", type=int, default=45)
    args = parser.parse_args()
    if min(args.memory_mib, args.cpu_seconds) <= 0:
        parser.error("Resource limits must be positive")
    byte_limit = args.memory_mib * 1024 * 1024
    resource.setrlimit(resource.RLIMIT_AS, (byte_limit, byte_limit))
    resource.setrlimit(resource.RLIMIT_CPU, (args.cpu_seconds, args.cpu_seconds))
    started = time.perf_counter()
    before = resource.getrusage(resource.RUSAGE_SELF)
    raw = args.witness_json.read_bytes()
    data = json.loads(raw)
    rs = data["residuals"]
    assert len(rs) == 16 and all(len(row) == 16 for row in rs)
    assert all(len(row) == 16 for plane in rs for row in plane)
    residuals = [[[polynomial(p) for p in row] for row in plane] for plane in rs]
    embedding = [[polynomial(p) for p in row] for row in data["embeddings"][2]]
    denominator = polynomial(data["emb_den"][2])
    pivots = data["pivots"][2]
    assert len(embedding) == 16 and all(len(row) == 8 for row in embedding)
    assert pivots == [12, 7, 9, 10, 11, 14, 5, 2]
    for a, k in enumerate(pivots):
        assert all(embedding[k][b] == (denominator if a == b else {}) for b in range(8))

    records = []
    for k in range(16):
        for i in range(16):
            for j in range(16):
                left = multiply(denominator, residuals[i][j][k])
                right = {}
                raw_products = len(denominator) * len(residuals[i][j][k])
                sum_input_terms = 0
                maximum_product = len(left)
                maximum_cartesian = len(denominator) * len(residuals[i][j][k])
                for a in range(8):
                    r = residuals[i][j][pivots[a]]
                    size = len(embedding[k][a]) * len(r)
                    raw_products += size
                    maximum_cartesian = max(maximum_cartesian, size)
                    product = multiply(embedding[k][a], r)
                    sum_input_terms += len(product)
                    maximum_product = max(maximum_product, len(product))
                    add_into(right, product)
                if left != right:
                    raise SystemExit(f"Mode-2 rational identity failed at {(i, j, k)}")
                records.append({
                    "coordinate": [i, j, k],
                    "residual_terms": len(residuals[i][j][k]),
                    "raw_product_terms_total": raw_products,
                    "largest_single_cartesian_product": maximum_cartesian,
                    "largest_normalized_product": maximum_product,
                    "right_sum_input_terms": sum_input_terms,
                    "right_normalized_terms": len(right),
                    "subtraction_input_terms": len(left) + len(right),
                })
    zero_rows = [k for k in range(16) if not any(embedding[k])]
    assert zero_rows == [6, 13]
    assert all(not residuals[i][j][k] for k in zero_rows for i in range(16) for j in range(16))
    after = resource.getrusage(resource.RUSAGE_SELF)
    report = {
        "evidence_type": "exact rational computational replay; not kernel verification",
        "mode": 2,
        "witness_sha256": hashlib.sha256(raw).hexdigest(),
        "identities_checked": len(records),
        "failed_identities": 0,
        "kernel_verified": False,
        "zero_embedding_rows": zero_rows,
        "zero_residual_coordinates_on_zero_rows": 512,
        "pivot_rows": pivots,
        "pivot_coordinates": 2048,
        "nonzero_embedding_entries": sum(bool(p) for row in embedding for p in row),
        "residual_term_histogram": dict(sorted(Counter(len(p) for plane in residuals for row in plane for p in row).items())),
        "maximums": {
            field: max(records, key=lambda item: item[field])
            for field in ["residual_terms", "raw_product_terms_total", "largest_single_cartesian_product",
                          "largest_normalized_product", "right_sum_input_terms", "subtraction_input_terms"]
        },
        "rows": [
            {
                "k": k,
                "nonzero_embedding_columns": [a for a in range(8) if embedding[k][a]],
                "maximum_work_coordinate": max((r for r in records if r["coordinate"][2] == k),
                                               key=lambda r: r["raw_product_terms_total"]),
            } for k in range(16)
        ],
        "resources": {
            "address_space_limit_bytes": byte_limit,
            "cpu_limit_seconds": args.cpu_seconds,
            "wall_seconds": time.perf_counter() - started,
            "user_cpu_seconds": after.ru_utime - before.ru_utime,
            "system_cpu_seconds": after.ru_stime - before.ru_stime,
            "peak_rss_kib": after.ru_maxrss,
        },
    }
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded)
    print(json.dumps({key: report[key] for key in ["evidence_type", "identities_checked",
          "nonzero_embedding_entries", "zero_residual_coordinates_on_zero_rows", "maximums", "resources"]}, indent=2))


if __name__ == "__main__":
    main()
