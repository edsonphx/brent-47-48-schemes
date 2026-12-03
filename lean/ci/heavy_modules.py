#!/usr/bin/env python3
"""List the memory-heavy modules a target needs, dependencies first.

Static estimate only (no Lean): a module is heavy when it has at least
`--min` kernel decisions (`decide +kernel`) or `maxHeartbeats 0` blocks.
Used by `ci/staged_build.sh` to build heavy modules one at a time.

    python3 ci/heavy_modules.py Brent.Paper2.DPS48Closure [--min 8]
"""

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r"^import\s+(\S+)", re.M)


def modules():
    out = {}
    for f in ROOT.rglob("*.lean"):
        rel = f.relative_to(ROOT)
        if ".lake" in rel.parts:
            continue
        out[".".join(rel.with_suffix("").parts)] = f
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("targets", nargs="+")
    ap.add_argument("--min", type=int, default=8)
    ap.add_argument("--scores", action="store_true")
    a = ap.parse_args()
    files = modules()
    imports = {m: [i for i in IMPORT.findall(f.read_text()) if i in files] for m, f in files.items()}
    order, seen = [], set()

    def visit(m):          # iterative post-order DFS: dependencies first
        stack = [(m, iter(imports[m]))]
        seen.add(m)
        while stack:
            node, it = stack[-1]
            nxt = next((i for i in it if i not in seen), None)
            if nxt is None:
                stack.pop()
                order.append(node)
            else:
                seen.add(nxt)
                stack.append((nxt, iter(imports[nxt])))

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
