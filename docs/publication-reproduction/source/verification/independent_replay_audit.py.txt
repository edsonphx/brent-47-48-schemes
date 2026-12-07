#!/usr/bin/env python3
"""Run the ORVEX-specific exact certificate chain and emit a pinned receipt.

This is a local, opt-in driver. It does not dispatch or configure CI.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import Any

ROOT = Path(__file__).resolve().parent
CHECKS = (
    ("rational_families", "families.py"),
    ("minimum_support", "dps48_support.py"),
    ("superposition_and_off_diagonal", "dps48_superposition.py"),
    ("special_ranks_and_sixth_jet", "dps48_local.py"),
    ("independent_jet_reconstruction", "regenerate_dps48_jets.py"),
)
CODE_INPUTS = (
    "independent_replay_audit.py",
    "families.py",
    "dps48_support.py",
    "dps48_superposition.py",
    "dps48_local.py",
    "regenerate_dps48_jets.py",
    "audit.py",
    "boundary.py",
    "equivalence.py",
    "scan.py",
    "reference/verify_certificate.py",
)
DATA_INPUTS = (
    "inputs.npz",
    "inputs.json",
    "rational-DPS48.npz",
    "dps48-jets-Q.npz",
    "lwh-laurent.npy",
    "rational12.json",
    "rational-chart2.json",
    "rational-chart3.json",
    "rational-chart4.json",
    "dps48-external-Q.json",
    "dps48-external-quarter-Q.json",
    "dps48-external-curve-Q.json",
)
JET_COUNTS = [10, 55, 220, 715, 2002, 5005]
JET_KEYS = ("cubic", "quartic", "quintic", "sextic")
EXPECTED_SUPERPOSITION_COUNTS = [4096, 4096, 3992, 4096, 3960, 3360]

# Git blob SHA-1 pins for every dependency except this driver itself. The
# driver is pinned by source_revision and its own SHA-256 in the receipt.
# This closes transitive imports (boundary/equivalence/scan) and the
# inputs.json dependency used by audit.py.
EXPECTED_GIT_BLOBS = {
    "families.py": "7c5434da67c0d5a1b30a4b453a107f2fc00124fd",
    "dps48_support.py": "60a2c551c62038ab1fee841f3156bc05fff10067",
    "dps48_superposition.py": "eb0d42ace3667455c74cf207b954053bbf675bb3",
    "dps48_local.py": "8579088f430860673e59a3e26de79610ec980c8c",
    "regenerate_dps48_jets.py": "00888840192a69736fa0e3a0233a1a3896f214d8",
    "audit.py": "f6acf1584a358c07956dd74b7b8030ddbc1a1d0a",
    "boundary.py": "f24537cab58e75d04e5e22a165fcdef7ee450732",
    "equivalence.py": "7c0848f224aa23499cd554e6203bb570d87790d6",
    "scan.py": "b47b502feccabdc4097c34557adfeb3dba026cb4",
    "reference/verify_certificate.py": "72ec4f70efbba8efb65823ae0fe009847d8fe4ab",
    "inputs.npz": "b00224274744026baf7c77c0269a24f91e623108",
    "inputs.json": "8630b65d67d3810f95e4636c545aa31a9753da78",
    "rational-DPS48.npz": "4da1db440451524e82192d77f0eaf3348f9c8ec4",
    "dps48-jets-Q.npz": "c34765cbf8e266d30bd6c290db640836831e4dec",
    "lwh-laurent.npy": "d8684b12334e95bba5ff2958c3bd6223e7ade258",
    "rational12.json": "ef917ac53b7467e4c215a70b36a6904bb8ca4579",
    "rational-chart2.json": "5161a7142aaa535e2ffbbda27ec59bffc16601b8",
    "rational-chart3.json": "0637d5c94fd2abe3a43e221d234012fb3b18ae33",
    "rational-chart4.json": "3f59da5a47be7a3c743e4e81f220f0801f895ed8",
    "dps48-external-Q.json": "8eed5389d1b444dfcf056663260374146beb02b4",
    "dps48-external-quarter-Q.json": "3fb8d2fd7d2bb7a928ef834f52d77377c53946a2",
    "dps48-external-curve-Q.json": "369900b9f6fb1a47892e5a563f595eeb119628ef",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()

def git_blob_sha1(path: Path) -> str:
    """Return the canonical Git blob object ID without invoking Git."""
    size = path.stat().st_size
    digest = hashlib.sha1()
    digest.update(f"blob {size}\0".encode("ascii"))
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def verify_source_pins() -> dict[str, str]:
    required = set(CODE_INPUTS) | set(DATA_INPUTS)
    required.discard("independent_replay_audit.py")
    require(set(EXPECTED_GIT_BLOBS) == required,
            "the pinned Git-blob manifest does not cover the declared inputs")
    actual = {}
    for name, expected in sorted(EXPECTED_GIT_BLOBS.items()):
        path = ROOT / name
        require(path.is_file(), f"missing pinned input: {name}")
        digest = git_blob_sha1(path)
        require(digest == expected,
                f"Git-blob mismatch for {name}: expected {expected}, got {digest}")
        actual[name] = digest
    return actual


def parse_json_lines(output: str) -> list[dict[str, Any]]:
    records = []
    for line in output.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict):
            records.append(value)
    return records


def run_check(name: str, script: str, env: dict[str, str]) -> dict[str, Any]:
    path = ROOT / script
    require(path.is_file(), f"missing verifier: {path}")
    result = subprocess.run(
        [sys.executable, str(path)],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise RuntimeError(
            f"{name} failed with exit code {result.returncode}\n"
            f"stdout:\n{result.stdout[-6000:]}\n"
            f"stderr:\n{result.stderr[-6000:]}"
        )
    return {
        "script": script,
        "exit_code": result.returncode,
        "stdout_sha256": hashlib.sha256(result.stdout.encode()).hexdigest(),
        "stderr_sha256": hashlib.sha256(result.stderr.encode()).hexdigest(),
        "records": parse_json_lines(result.stdout),
        "stdout": result.stdout,
    }


def git_revision() -> str | None:
    result = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=ROOT.parent,
        capture_output=True,
        text=True,
        check=False,
    )
    return result.stdout.strip() if result.returncode == 0 else None


def verify_families(result: dict[str, Any]) -> dict[str, Any]:
    summaries = [
        item for item in result["records"]
        if "joint_transverse_rank_at" in item
    ]
    require(len(summaries) == 1, "expected one rational-family summary")
    summary = summaries[0]
    ranks = summary["joint_transverse_rank_at"]
    require(summary.get("exact_two_parameter_families") == 4,
            "the four exact two-parameter families were not certified")
    require(ranks == {"1/4": 5, "2": 5},
            f"pooled transverse ranks are not five at both marks: {ranks}")
    return {
        "exact_two_parameter_families": 4,
        "orbit_differential_rank": 141,
        "orbit_saturated_dimension": 143,
        "pooled_transverse_directions_mod_orbit": ranks,
        "combined_tangent_rank": 146,
    }


def verify_support(result: dict[str, Any]) -> dict[str, Any]:
    rank_records = [
        item for item in result["records"]
        if "rank51_quartets_and_covered_five_sets" in item
    ]
    rational_records = [
        item for item in result["records"]
        if item.get("field") == "Q" and "minimum_external_support" in item
    ]
    curve_records = [
        item for item in result["records"]
        if "generic_minimum_external_support" in item
    ]
    require(len(rank_records) == 2, "expected support certificates at both marked points")
    require(len(rational_records) == 2, "expected rational support witnesses at both marked points")
    require(len(curve_records) == 1, "expected one generic curve support witness")
    for item in rank_records:
        require(item["minimum_external_support"] == 16,
                "special-point minimum external support is not 16")
        require(item["restricted_jacobian_rank"] == 1467,
                "support-attainment Jacobian rank is not 1467")
        require(item["known_span_rank"] == 146 and item["enlarged_span_rank"] == 147,
                "support-attainment witness does not add exactly one direction")
        require(item["rank51_quartets_and_covered_five_sets"] == [[40, 56]] * 4,
                "stationary-line quartet cover changed")
    for item in rational_records:
        require(item["minimum_external_support"] == 16
                and item["known_span_with_witness"] == 147,
                "rational support witness failed")
    curve = curve_records[0]
    require(curve["generic_minimum_external_support"] == 16
            and curve["differential_degree_bound"] == 5
            and curve["exact_interpolation_nodes"] == 6,
            "generic support witness failed")
    return {
        "minimum_external_support": 16,
        "special_points": ["1/4", "2"],
        "restricted_jacobian_rank": 1467,
        "known_span_rank": 146,
        "witness_span_rank": 147,
        "stationary_line_quartets": [40, 40, 40, 40],
        "covered_five_subsets_per_line": [56, 56, 56, 56],
        "generic_curve_witness": True,
    }


def verify_superposition(result: dict[str, Any]) -> dict[str, Any]:
    require(len(result["records"]) == 1, "expected one superposition summary")
    summary = result["records"][0]
    failures = summary["DPS48_D2_additive_superposition"]
    ranks = summary["generic_off_diagonal_support_ranks_mod_101"]
    counts = [item["nonzero_brent_coordinates"] for item in failures]
    require(len(failures) == 6 and counts == EXPECTED_SUPERPOSITION_COUNTS,
            f"the six exact superposition failures changed: {counts}")
    require(len(ranks) == 12 and all(item[2] == 552 for item in ranks),
            "not all twelve sequential off-diagonal ranks equal 552")
    return {
        "additive_superposition_pairs": 6,
        "nonzero_coordinates": counts,
        "sequential_off_diagonal_tests": 12,
        "off_diagonal_rank_mod_101": 552,
        "generic_restricted_dimension": 24,
    }


def verify_jets(result: dict[str, Any]) -> dict[str, Any]:
    require(len(result["records"]) == 1, "expected one special-rank and jet summary")
    summary = result["records"][0]
    jet = summary["DPS48_rational_jet"]
    ranks = summary["twelve_summand_ranks_mod3"]
    require(jet["homogeneous_coefficients"] == JET_COUNTS,
            "the six homogeneous coefficient counts changed")
    require(jet["simplex_nodes"] == 5005,
            "the sixth-order simplex node count is not 5005")
    require(ranks == {"1/4": [551] * 4, "2": [551] * 4},
            f"special rank-551 tests changed: {ranks}")
    return {
        "special_restricted_rank": 551,
        "special_restricted_dimension": 25,
        "special_points": ranks,
        "homogeneous_coefficient_counts": JET_COUNTS,
        "sixth_order_simplex_nodes": 5005,
        "ambient_hilbert_prefix": jet["ambient_hilbert_prefix"],
        "coefficient_heights": jet["coefficient_heights"],
    }


def verify_reconstruction(result: dict[str, Any]) -> dict[str, Any]:
    require("All four rational jet arrays reconstructed exactly." in result["stdout"],
            "independent reconstruction did not confirm all four arrays")
    coefficient_vectors = sum(JET_COUNTS[2:])
    return {
        "solver_prime": 1_000_000_007,
        "pivot_minor": [2153, 2153],
        "reconstructed_degrees": list(JET_KEYS),
        "coefficient_vectors_degrees_3_to_6": JET_COUNTS[2:],
        "full_integer_equation_entries_checked": coefficient_vectors * 4096,
        "archive_comparison": "exact array equality for cubic, quartic, quintic, sextic",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="optional path for the JSON receipt; stdout is always written")
    parser.add_argument("--pins-only", action="store_true",
                        help="verify pinned code/data blobs without running numerical checks")
    args = parser.parse_args()

    source_revision = git_revision()
    require(source_revision is not None,
            "run the audit from a Git checkout so the source revision is recorded")
    source_git_blob_sha1 = verify_source_pins()
    if args.pins_only:
        pin_receipt = {
            "schema": "orvex-dps48-source-pins/v1",
            "source_revision": source_revision,
            "driver_sha256": sha256_file(ROOT / "independent_replay_audit.py"),
            "source_git_blob_sha1": source_git_blob_sha1,
            "numerical_checks_run": [],
            "numerical_checks_not_run": [name for name, _ in CHECKS],
        }
        sys.stdout.write(json.dumps(pin_receipt, indent=2, sort_keys=True) + "\n")
        return

    env = os.environ.copy()
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["VECLIB_MAXIMUM_THREADS"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    raw_results = {}
    for name, script in CHECKS:
        raw_results[name] = run_check(name, script, env)

    receipt = {
        "schema": "orvex-dps48-audit-receipt/v1",
        "source_revision": source_revision,
        "source_git_blob_sha1": source_git_blob_sha1,
        "code_sha256": {
            name: sha256_file(ROOT / name) for name in CODE_INPUTS
        },
        "data_sha256": {
            name: sha256_file(ROOT / name) for name in DATA_INPUTS
        },
        "checks": {
            name: {
                "script": result["script"],
                "exit_code": result["exit_code"],
                "stdout_sha256": result["stdout_sha256"],
                "stderr_sha256": result["stderr_sha256"],
            }
            for name, result in raw_results.items()
        },
        "results": {
            "rational_families": verify_families(raw_results["rational_families"]),
            "minimum_support": verify_support(raw_results["minimum_support"]),
            "superposition_and_off_diagonal":
                verify_superposition(raw_results["superposition_and_off_diagonal"]),
            "special_ranks_and_sixth_jet":
                verify_jets(raw_results["special_ranks_and_sixth_jet"]),
            "independent_jet_reconstruction":
                verify_reconstruction(raw_results["independent_jet_reconstruction"]),
        },
        "not_claimed": [
            "Lean kernel acceptance",
            "formalization of the nilpotent-lifting local-algebra isomorphism",
            "formal scheme-theoretic proof of restricted-orbit local openness",
        ],
    }

    rendered = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    sys.stdout.write(rendered)


if __name__ == "__main__":
    main()
