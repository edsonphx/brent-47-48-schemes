#!/usr/bin/env python3
"""Compile explicit ambient benchmark targets, sequentially and with limits.

This is a local diagnostic runner, not a production build or a replacement for
Lake's release cache. It writes to .lake/ambient-bench by default. The optional
--dependencies switch visits local imports only; it never builds Mathlib or
downloads anything. External dependencies must already exist at the pinned
versions. A failed or resource-limited target stops the run immediately.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("modules", nargs="+")
    ap.add_argument("--dependencies", action="store_true")
    ap.add_argument("--lake", default="lake")
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--wall-seconds", type=int, default=60)
    ap.add_argument("--cpu-seconds", type=int, default=45)
    ap.add_argument("--memory-mib", type=int, default=2048)
    ap.add_argument("--output-dir", type=Path, default=ROOT / ".lake/ambient-bench")
    ap.add_argument("--report", type=Path, required=True)
    args = ap.parse_args()
    if min(args.wall_seconds, args.cpu_seconds, args.memory_mib) <= 0:
        ap.error("resource limits must be positive")
    dest = args.output_dir.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    lean_path = subprocess.check_output([args.lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    pin = (ROOT / "lean-toolchain").read_text() + (ROOT / "lake-manifest.json").read_text()
    env = {**os.environ, "LEAN_PATH": str(dest) + os.pathsep + lean_path}
    order, seen, fingerprints = [], set(), {}

    def source(module): return ROOT / (module.replace(".", "/") + ".lean")

    def visit(module):
        if module in seen: return
        seen.add(module)
        file = source(module)
        if not file.exists(): raise SystemExit(f"No local source: {module}")
        text = file.read_text()
        deps = [name for name in re.findall(r"^import\s+(\S+)", text, re.M) if source(name).exists()]
        if args.dependencies:
            for dep in deps: visit(dep)
        dep_keys = []
        for dep in deps:
            stamp = dest / (dep.replace(".", "/") + ".ambient.json")
            dep_keys.append(fingerprints.get(dep, stamp.read_text() if stamp.exists() else "unmanaged:" + dep))
        fingerprints[module] = hashlib.sha256((text + pin + version + str(dep_keys) + "-j1 -DElab.async=false -s65536").encode()).hexdigest()
        order.append(module)

    for module in args.modules: visit(module)
    report = dict(toolchain=version, limits=dict(wall_seconds=args.wall_seconds,
        cpu_seconds=args.cpu_seconds, address_space_mib=args.memory_mib),
        modules_requested=args.modules, dependencies=args.dependencies,
        production_build=False, results=[])
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save(): args.report.write_text(json.dumps(report, indent=2) + "\n")

    for module in order:
        target = dest / (module.replace(".", "/") + ".olean")
        stamp = target.with_suffix(".ambient.json")
        digest = fingerprints[module]
        if target.exists() and stamp.exists() and stamp.read_text() == digest:
            report["results"].append(dict(module=module, status="reused-local-diagnostic", fingerprint=digest))
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        log = target.with_suffix(".log")
        command = [args.lean, "-j1", "-DElab.async=false", "-s", "65536", "-o", str(target), str(source(module))]

        def limits():
            resource.setrlimit(resource.RLIMIT_AS, (args.memory_mib * 1024**2,) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (args.cpu_seconds,) * 2)

        started = time.monotonic()
        with log.open("w") as out:
            child = subprocess.Popen(command, cwd=ROOT, env=env, stdout=out,
                stderr=subprocess.STDOUT, start_new_session=True, preexec_fn=limits)
            timed_out = False
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid: break
                if time.monotonic() - started >= args.wall_seconds:
                    timed_out = True
                    os.killpg(child.pid, signal.SIGKILL)
                    _, status, usage = os.wait4(child.pid, 0)
                    break
                time.sleep(0.05)
            child.returncode = os.waitstatus_to_exitcode(status)
        result = dict(module=module, command=command, fingerprint=digest,
            status="kernel-compiled" if child.returncode == 0 and not timed_out else "failed",
            exit_code=child.returncode, wall_limit_hit=timed_out,
            wall_seconds=time.monotonic()-started, user_cpu_seconds=usage.ru_utime,
            system_cpu_seconds=usage.ru_stime, peak_rss_kib=usage.ru_maxrss,
            log=str(log))
        report["results"].append(result)
        print(json.dumps(result), flush=True)
        if child.returncode or timed_out:
            result["diagnostic"] = log.read_text()
            save()
            raise SystemExit(1)
        stamp.write_text(digest)
        save()
    save()


if __name__ == "__main__": main()
