#!/usr/bin/env python3
"""List the memory-heavy modules a target needs, dependencies first.

Static estimate only (no Lean): a module is heavy when it has at least
`--min` kernel decisions (`decide +kernel`) or `maxHeartbeats 0` blocks.
Used by `ci/staged_build.sh` to build heavy modules one at a time.

    python3 ci/heavy_modules.py Brent.Paper2.DPS48Closure [--min 8]
"""

import argparse
from pathlib import Path

from active_lean_targets import inventory, imports as header_imports, module

ROOT = Path(__file__).resolve().parent.parent
def modules():
    paths, _ = inventory(ROOT.parent)
    return {module(path): ROOT.parent / path for path in paths}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("targets", nargs="+")
    ap.add_argument("--min", type=int, default=8)
    ap.add_argument("--scores", action="store_true")
    a = ap.parse_args()
    files = modules()
    missing = sorted(set(a.targets) - files.keys())
    if missing:
        ap.error("unknown or retired Lean target(s): " + ", ".join(missing))

    def dependencies(m):
        return (i for i in header_imports(files[m]) if i in files)
    order, seen = [], set()

    def visit(m):          # iterative post-order DFS: dependencies first
        stack = [(m, iter(dependencies(m)))]
        seen.add(m)
        while stack:
            node, it = stack[-1]
            nxt = next((i for i in it if i not in seen), None)
            if nxt is None:
                stack.pop()
                order.append(node)
            else:
                seen.add(nxt)
                stack.append((nxt, iter(dependencies(nxt))))

    for t in a.targets:
        if t not in seen:
            visit(t)
    for m in order:
        text = files[m].read_text()
        score = text.count("decide +kernel") + text.count("maxHeartbeats 0")
        if score >= a.min:
            print(f"{score} {m}" if a.scores else m)


if __name__ == "__main__":
    main()
