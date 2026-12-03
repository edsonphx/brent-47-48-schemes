#!/usr/bin/env python3
"""Bounded Lean-kernel profiling; never builds or downloads dependencies.

Compile one projected coordinate, or one supplied certificate source, using
already built imports. Linux wait4 supplies actual child CPU and peak RSS.
Generated arithmetic certificates use kernel_rfl, not native_decide/#eval.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import time


def parse_coordinate(text: str) -> tuple[int, int, int]:
    try:
        coordinate = tuple(int(x) for x in text.split(","))
    except ValueError as error:
        raise argparse.ArgumentTypeError("Use a,b,c with indices in 0..7") from error
    if len(coordinate) != 3 or any(i < 0 or i > 7 for i in coordinate):
        raise argparse.ArgumentTypeError("Use a,b,c with indices in 0..7")
    return coordinate


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def short_command(command: list[str], cwd: Path) -> str:
    try:
        result = subprocess.run(command, cwd=cwd, text=True, capture_output=True,
                                check=False, timeout=10)
    except (OSError, subprocess.TimeoutExpired):
        return "unavailable"
    return (result.stdout or result.stderr).strip()


def coordinate_source(coordinate: tuple[int, int, int], variant: str) -> str:
    a, b, c = coordinate
    if variant == "original":
        dependency = "Brent.Paper2.Archive.Ambient.Residual"
        goal = f"projectedCheck {a} {b} {c} = true"
    else:
        dependency = "Brent.Paper2.Archive.Ambient.ProjectedEval"
        goal = f"""ProjectedEval.checkValues
      (ActualTransport.actual.tensorNum ({a},{b},{c}))
      (ActualTransport.actual.tensorDen ({a},{b},{c}))
      ProjectedEval.fastDenominator
      (ProjectedEval.residualValues ProjectedEval.fastDenominator
        (fun q m i => ProjectedEval.fastOuter q m (pivots m i)) {a} {b} {c}) = true"""
    return f"""import {dependency}
import Brent.Paper2.Archive.KernelReflexivity

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Brent.Paper2.Archive.AmbientChart.ProjectedProfile
open SparseRat SparsePullback TransportCheck
open scoped AmbientChart

theorem coordinate_checked : {goal} := by
  kernel_rfl

end Brent.Paper2.Archive.AmbientChart.ProjectedProfile
"""


def lean_environment(compiled_root: Path) -> dict[str, str]:
    """Discover existing .olean directories; do not invoke Lake."""
    directories = [compiled_root / ".lake/build/lib/lean"]
    directories += sorted((compiled_root / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env = os.environ.copy()
    existing = env.get("LEAN_PATH", "")
    parts = [str(p.resolve()) for p in directories if p.is_dir()]
    if existing:
        parts.append(existing)
    env["LEAN_PATH"] = os.pathsep.join(parts)
    return env


def run_bounded(command: list[str], cwd: Path, env: dict[str, str],
                output: Path, wall_limit: float, memory_mib: int) -> dict:
    address_space_bytes = 2 * memory_mib * 1024 * 1024

    def limits() -> None:
        resource.setrlimit(resource.RLIMIT_AS, (address_space_bytes, address_space_bytes))
        cpu_limit = math.ceil(wall_limit) + 2
        resource.setrlimit(resource.RLIMIT_CPU, (cpu_limit, cpu_limit))

    started = time.perf_counter()
    timed_out = False
    with (output / "stdout.log").open("wb") as stdout, (output / "stderr.log").open("wb") as stderr:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdout=stdout, stderr=stderr,
                                   start_new_session=True, preexec_fn=limits)
        while True:
            pid, status, usage = os.wait4(process.pid, os.WNOHANG)
            if pid:
                break
            if time.perf_counter() - started >= wall_limit:
                timed_out = True
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                _, status, usage = os.wait4(process.pid, 0)
                break
            time.sleep(0.05)
        process.returncode = os.waitstatus_to_exitcode(status)
    elapsed = time.perf_counter() - started
    diagnostics = (output / "stdout.log").read_text(errors="replace") + \
        (output / "stderr.log").read_text(errors="replace")
    if timed_out:
        outcome = "timeout"
    elif process.returncode == 0:
        outcome = "kernel_checked"
    elif ("object file" in diagnostics and "does not exist" in diagnostics) or \
            "unknown module prefix" in diagnostics:
        outcome = "missing_prebuilt_dependency"
    else:
        outcome = "compile_error"
    return {
        "outcome": outcome,
        "exit_code": process.returncode,
        "wall_seconds": elapsed,
        "user_cpu_seconds": usage.ru_utime,
        "system_cpu_seconds": usage.ru_stime,
        "peak_rss_kib": usage.ru_maxrss,
        "rss_measurement": "Linux wait4 ru_maxrss, not a sampled estimate",
        "wall_limit_seconds": wall_limit,
        "lean_memory_limit_mib": memory_mib,
        "address_space_limit_mib": 2 * memory_mib,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project-root", type=Path, default=Path(__file__).resolve().parents[1],
                        help="Lean project directory containing lean-toolchain")
    parser.add_argument("--compiled-root", type=Path,
                        help="Directory with existing .lake builds; defaults to project root")
    parser.add_argument("--lean", default="lean", help="Exact Lean 4.29.1 executable")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--coordinate", type=parse_coordinate, default=(0, 0, 0))
    selection.add_argument("--source", type=Path,
                           help="Compile this existing certificate module instead of generating a coordinate")
    parser.add_argument("--variant", choices=("original", "cached-unbound"), default="original",
                        help="cached-unbound keeps original archive data; it does not benchmark literal reuse")
    parser.add_argument("--timeout", type=float, default=30.0)
    parser.add_argument("--memory-mib", type=int, default=2048)
    parser.add_argument("--output", type=Path, required=True,
                        help="New directory for source, logs, compiled certificate and result.json")
    args = parser.parse_args()
    if sys.platform != "linux":
        parser.error("This harness requires Linux for wait4 RSS units and process limits")
    if args.timeout <= 0 or args.memory_mib < 128:
        parser.error("Require --timeout > 0 and --memory-mib >= 128")
    project_root = args.project_root.resolve()
    compiled_root = (args.compiled_root or project_root).resolve()
    toolchain = project_root / "lean-toolchain"
    if not toolchain.is_file() or toolchain.read_text().strip() != "leanprover/lean4:v4.29.1":
        parser.error("The selected project must pin leanprover/lean4:v4.29.1")
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("Lean executable unavailable; no installation/build is attempted")
    version = short_command([lean, "--version"], project_root)
    if "version 4.29.1," not in version:
        parser.error(f"Expected exact Lean 4.29.1, received: {version}")
    supplied_source = args.source.resolve() if args.source is not None else None
    if supplied_source is not None:
        if not supplied_source.is_file() or supplied_source.suffix != ".lean":
            parser.error("--source must be an existing Lean source file")
        if not supplied_source.is_relative_to(project_root):
            parser.error("--source must be inside --project-root")
    output = args.output.resolve()
    if output.exists():
        parser.error("--output must be a new directory; prior measurements are never overwritten")
    output.mkdir(parents=True)
    if supplied_source is None:
        source = output / "ProjectedCoordinateProfile.lean"
        source.write_text(coordinate_source(args.coordinate, args.variant), encoding="utf-8")
        module_root = output
        scope = {"kind": "single_projected_coordinate", "coordinate": args.coordinate,
                 "variant": args.variant}
    else:
        source = supplied_source
        module_root = project_root
        scope = {"kind": "supplied_certificate_module", "source": str(source)}
    olean, ilean = output / "certificate.olean", output / "certificate.ilean"
    env = lean_environment(compiled_root)
    command = [lean, "-j1", "-M", str(args.memory_mib), "--profile", "--stats",
               "-R", str(module_root), "-o", str(olean), "-i", str(ilean), str(source)]
    measured = run_bounded(command, project_root, env, output, args.timeout, args.memory_mib)
    manifest = project_root / "lake-manifest.json"
    compiled_manifest = compiled_root / "lake-manifest.json"
    result = {
        "scope": scope,
        "lean_version": version,
        "toolchain": toolchain.read_text().strip(),
        "project_commit": short_command(["git", "rev-parse", "HEAD"], project_root),
        "lake_manifest_sha256": sha256(manifest) if manifest.is_file() else None,
        "compiled_root": str(compiled_root),
        "compiled_root_commit": short_command(["git", "rev-parse", "HEAD"], compiled_root),
        "compiled_root_manifest_sha256":
            sha256(compiled_manifest) if compiled_manifest.is_file() else None,
        "prebuilt_dependencies_rechecked": False,
        "source_sha256": sha256(source),
        "source_bytes": source.stat().st_size,
        "olean_bytes": olean.stat().st_size if olean.is_file() else None,
        "ilean_bytes": ilean.stat().st_size if ilean.is_file() else None,
        "command": command,
        "lean_path": env["LEAN_PATH"],
        "dependency_builds_started": False,
        "measurements": measured,
    }
    (output / "result.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n",
                                        encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0 if measured["outcome"] == "kernel_checked" else 1


if __name__ == "__main__":
    raise SystemExit(main())
