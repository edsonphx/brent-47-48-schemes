#!/usr/bin/env python3
"""Run one resource-limited ambient Lean probe or 16-coordinate leaf.

This runner never invokes ``lake build``. Its imports must already have compiled
dependencies. Use the same limits with --original for a comparable baseline.
Successful compilation verifies only the requested target, not the full mode.
The default mode is 2; --mode 0 and --mode 1 use their dedicated checker paths.
Single-coordinate probes exercise the literal checker even on pivot rows;
--leaf measures the actual selected structural or closed proof source.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
CHECKERS = {
    0: ("Brent.Paper2.Archive.Ambient.Flatten0.Check", "Certificates.flatten0Certificate"),
    1: ("Brent.Paper2.Archive.Ambient.Flatten1.Check", "Flatten1Certificate.cachedCheck"),
    2: ("Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Check", "Certificates.flatten2Check"),
}


def bounded_tuple(text: str, count: int) -> tuple[int, ...]:
    try:
        values = tuple(int(item) for item in text.split(","))
    except ValueError as error:
        raise argparse.ArgumentTypeError("Use comma-separated integer coordinates") from error
    if len(values) != count or any(value < 0 or value >= 16 for value in values):
        raise argparse.ArgumentTypeError(f"Expected {count} coordinates, each in [0,15]")
    return values


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--probe", type=lambda x: bounded_tuple(x, 3), metavar="I,J,K")
    target.add_argument("--leaf", type=lambda x: bounded_tuple(x, 2), metavar="ROW,OTHER",
                        help="mode 0: I,J; mode 1: J,I; mode 2: K,I")
    parser.add_argument("--mode", type=int, choices=[0, 1, 2], default=2)
    parser.add_argument("--original", action="store_true", help="probe the original checker")
    parser.add_argument("--lake", default="lake", help="path to the pinned toolchain's lake")
    parser.add_argument("--lean", help="run this Lean binary directly with the inherited LEAN_PATH")
    parser.add_argument("--olean-dir", type=Path, help="prepend an isolated compiled-module directory")
    parser.add_argument("--seconds", type=int, default=60, help="wall time limit")
    parser.add_argument("--cpu-seconds", type=int, default=45, help="per-process CPU limit")
    parser.add_argument("--memory-mib", type=int, default=6144, help="address-space limit")
    parser.add_argument("--output", type=Path, help="optional JSON report path")
    args = parser.parse_args()
    if min(args.seconds, args.cpu_seconds, args.memory_mib) <= 0:
        parser.error("All resource limits must be positive")
    if args.original and not args.probe:
        parser.error("--original is supported only with a single --probe")
    executable = shutil.which(args.lean or args.lake)
    if executable is None:
        raise SystemExit(f"Pinned toolchain executable unavailable: {args.lean or args.lake}; no benchmark ran.")
    environment = os.environ.copy()
    overlay = str(args.olean_dir.resolve()) if args.olean_dir else None

    with tempfile.TemporaryDirectory(prefix="ambient-flatten-") as directory:
        if args.probe:
            i, j, k = args.probe
            imports = ["Brent.Paper2.Archive.KernelReflexivity"]
            if args.original:
                imports.append("Brent.Paper2.Archive.Ambient.Residual")
                expression = f"flattenCheck {args.mode} {i} {j} {k}"
            else:
                module, checker = CHECKERS[args.mode]
                imports.append(module)
                expression = f"{checker} {i} {j} {k}"
            source = "\n".join([
                *[f"import {name}" for name in imports],
                "set_option Elab.async false",
                "set_option maxRecDepth 1000000",
                "set_option maxHeartbeats 0",
                "open Brent.Paper2.Archive.AmbientChart",
                f"theorem ambientFlattenBenchmark : {expression}=true := by kernel_rfl",
                "#print axioms ambientFlattenBenchmark",
                "",
            ])
            file = Path(directory) / "AmbientFlattenBenchmark.lean"
            file.write_text(source)
            coordinates = [list(args.probe)]
        else:
            row, other = args.leaf
            if args.mode == 0:
                i, j = row, other
                path = f"Flatten0/Block{i:02d}_{j:02d}.lean"
                coordinates = [[i, j, k] for k in range(16)]
            elif args.mode == 1:
                j, i = row, other
                path = f"Flatten1/Row{j:02d}I{i:02d}.lean"
                coordinates = [[i, j, k] for k in range(16)]
            else:
                k, i = row, other
                path = f"Certificates/Flatten2/CheckK{k:02d}I{i:02d}.lean"
                coordinates = [[i, j, k] for j in range(16)]
            file = LEAN / "Brent/Paper2/Archive/Ambient" / path
            source = file.read_text()
        lean_arguments = ["-DElab.async=false", "-j1", "-s", "65536", str(file)]
        if args.lean:
            command = [executable, *lean_arguments]
            if overlay:
                old_path = environment.get("LEAN_PATH", "")
                environment["LEAN_PATH"] = overlay + (os.pathsep + old_path if old_path else "")
        elif overlay:
            # Apply the overlay after `lake env`: Lake prepends workspace paths
            # to an inherited LEAN_PATH, which would otherwise hide our cache.
            bootstrap = (
                "import os,sys; p=os.environ.get('LEAN_PATH',''); "
                "os.environ['LEAN_PATH']=sys.argv[1]+(os.pathsep+p if p else ''); "
                "os.execvp('lean',['lean']+sys.argv[2:])"
            )
            command = [executable, "env", sys.executable, "-c", bootstrap, overlay, *lean_arguments]
        else:
            command = [executable, "env", "lean", *lean_arguments]
        byte_limit = args.memory_mib * 1024 * 1024

        def set_limits() -> None:
            resource.setrlimit(resource.RLIMIT_AS, (byte_limit, byte_limit))
            resource.setrlimit(resource.RLIMIT_CPU, (args.cpu_seconds, args.cpu_seconds))

        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        started = time.perf_counter()
        process = subprocess.Popen(
            command, cwd=LEAN, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, start_new_session=True, preexec_fn=set_limits, env=environment,
        )
        timeout_hit = False
        try:
            stdout, stderr = process.communicate(timeout=args.seconds)
        except subprocess.TimeoutExpired:
            timeout_hit = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                stdout, stderr = process.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                stdout, stderr = process.communicate()
        elapsed = time.perf_counter() - started
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        result = {
            "mode": args.mode,
            "target": "original-probe" if args.original else "cached-probe" if args.probe else "cached-leaf",
            "proof_path": "closed literal kernel_rfl" if args.probe else "proof source of the selected leaf",
            "coordinates": coordinates,
            "coordinate_count": len(coordinates),
            "command": command,
            "cwd": str(LEAN),
            "olean_directory_prepend": overlay,
            "dependency_environment": "inherited LEAN_PATH" if args.lean else "lake env",
            "dependency_builds_requested": False,
            "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
            "limits": {
                "wall_seconds": args.seconds,
                "cpu_seconds_per_process": args.cpu_seconds,
                "address_space_bytes": byte_limit,
            },
            "exit_code": process.returncode,
            "wall_limit_hit": timeout_hit,
            "wall_seconds": elapsed,
            "user_cpu_seconds": after.ru_utime - before.ru_utime,
            "system_cpu_seconds": after.ru_stime - before.ru_stime,
            "peak_rss_kib": after.ru_maxrss,
            "kernel_verified": process.returncode == 0 and not timeout_hit,
            "verification_scope": "Only the listed coordinates; imported dependencies were not rebuilt.",
            "stdout": stdout,
            "stderr": stderr,
        }
        encoded = json.dumps(result, indent=2) + "\n"
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(encoded)
        print(encoded, end="")
        raise SystemExit(0 if result["kernel_verified"] else 1)


if __name__ == "__main__":
    main()
