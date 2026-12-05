#!/usr/bin/env python3
"""Select affected kernel checks and include every audit's project imports."""
import argparse
import functools
import json
import os
import pathlib
import re
import subprocess
import sys

from closure_baseline import verified_baseline
from active_lean_targets import inventory

SHARED_INPUTS = {
    "lean/lean-toolchain", "lean/lakefile.toml", "lean/lakefile.lean",
    "lean/lake-manifest.json", "lean/ci/check_axioms.py",
    "lean/ci/closure_matrix.py", "lean/ci/closure_baseline.py",
    "lean/ci/test_closure_matrix.py", "lean/ci/test_closure_baseline.py",
    "lean/ci/test_check_axioms.py", ".github/workflows/lean-closure-foundations.yml",
    "lean/ci/active_lean_targets.py", "lean/ci/test_active_lean_targets.py",
    "docs/legacy-certificates/packed-elimination/manifest.json",
}


class Project:
    def __init__(self, root):
        self.root = pathlib.Path(root)

    def source(self, name):
        return self.root / "lean" / (name.replace(".", "/") + ".lean")

    @functools.cache
    def imports(self, name):
        text = self.source(name).read_text()
        lines = re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)",
                           text, re.M)
        return sorted({m for line in lines for m in line.split()
                       if self.source(m).is_file()})

    def closure(self, roots):
        seen = set()
        todo = list(roots)
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(self.imports(name))
        return {"lean/" + n.replace(".", "/") + ".lean" for n in seen}

    def matrix(self, groups, changed=None, previous=None):
        old = {g["name"]: g for g in previous or []}
        selected = []
        for group in groups:
            roots = group["targets"] + group["audits"]
            affected = (changed is None or bool(SHARED_INPUTS & changed)
                        or group != old.get(group["name"])
                        or bool(self.closure(roots) & changed))
            if affected:
                # Audits are source scripts outside the Brent library. Build their
                # imported Brent modules explicitly before running the scripts.
                targets = set(group["targets"])
                for audit in group["audits"]:
                    targets.update(self.imports(audit))
                selected.append({"name": group["name"],
                                 "targets": " ".join("+" + n for n in sorted(targets)),
                                 "audits": " ".join(group["audits"])})
        return {"include": selected}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    root = pathlib.Path(__file__).resolve().parents[2]
    inventory(root)  # fail before emitting any affected-audit build targets
    groups_path = "lean/ci/closure_groups.json"
    groups = json.loads((root / groups_path).read_text())
    changed = previous = None
    base = None if args.all else verified_baseline(root)
    if base:
        diff = subprocess.run(["git", "diff", "--no-renames", "--name-only", "-z", base, "HEAD"],
                              cwd=root, text=True, capture_output=True)
        old = subprocess.run(["git", "show", base + ":" + groups_path],
                             cwd=root, text=True, capture_output=True)
        if diff.returncode == 0 and old.returncode == 0:
            try:
                previous = json.loads(old.stdout)
                if not isinstance(previous, list) or not all(isinstance(g, dict) and "name" in g for g in previous):
                    raise ValueError("Invalid historical group inventory")
                changed = set(diff.stdout.rstrip("\0").split("\0")) if diff.stdout else set()
            except (ValueError, TypeError):
                changed = previous = None
    if changed is None:
        print("No compatible verified closure baseline; selecting all audit groups.", file=sys.stderr)
    matrix = Project(root).matrix(groups, changed, previous)
    encoded = json.dumps(matrix, separators=(",", ":"))
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a") as stream:
            stream.write("matrix=" + encoded + "\n")
            stream.write("has_work=" + str(bool(matrix["include"])).lower() + "\n")
    print(encoded)


if __name__ == "__main__":
    main()
