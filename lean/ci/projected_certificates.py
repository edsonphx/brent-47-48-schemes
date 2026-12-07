#!/usr/bin/env python3
"""Regenerate or source-check projected certificates without invoking Lean.

The three generators produce untrusted candidate values and Lean proof
obligations. A successful --check establishes deterministic source generation,
not Lean compilation, axiom acceptance, or measured performance.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="Compare committed generated files; do not change Lean source.")
    parser.add_argument("--probe", type=Path,
                        help="Optionally write one future benchmark source; never execute it.")
    parser.add_argument("--coordinate", type=int, nargs=3, default=(0, 0, 0),
                        metavar=("A", "B", "C"))
    args = parser.parse_args()
    if any(i < 0 or i >= 8 for i in args.coordinate):
        parser.error("Coordinate indices must be in 0..7")
    root = Path(__file__).resolve().parents[2]
    ci = root / "lean/ci"

    def run(name: str, *extra: str) -> None:
        command = [sys.executable, str(ci/name), *extra]
        if args.check:
            command.append("--check")
        subprocess.run(command, cwd=root, check=True)

    with tempfile.TemporaryDirectory(prefix="projected-candidates-") as temporary:
        directory = Path(temporary)
        basis, target = directory/"basis.json", directory/"target.json"
        run("generate_projected_basis.py", "--json", str(basis))
        run("generate_projected_source.py", "--json", str(target))
        extra = []
        if args.probe is not None:
            args.probe.parent.mkdir(parents=True, exist_ok=True)
            extra = ["--probe", str(args.probe.resolve()), "--probe-coordinate",
                     *map(str, args.coordinate)]
        run("generate_projected_coordinates.py", "--basis-json", str(basis),
            "--target-json", str(target), "--root", str(root), *extra)
    print("Source candidate check complete. Lean was not invoked.")


if __name__ == "__main__":
    main()
