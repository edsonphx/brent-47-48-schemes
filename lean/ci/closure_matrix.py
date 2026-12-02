#!/usr/bin/env python3
"""Select affected kernel checks and include every audit's project imports."""
import argparse
import functools
import json
import os
import pathlib
import re
import subprocess

SHARED_INPUTS = {
    "lean/lean-toolchain", "lean/lakefile.toml", "lean/lakefile.lean",
    "lean/lake-manifest.json", "lean/ci/check_axioms.py",
    "lean/ci/closure_matrix.py", ".github/workflows/lean-closure-foundations.yml",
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
    groups_path = "lean/ci/closure_groups.json"
    groups = json.loads((root / groups_path).read_text())
    changed = previous = None
    if not args.all and os.environ.get("GITHUB_EVENT_NAME") == "push":
        event = json.loads(pathlib.Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
        base = event.get("before", "")
        if re.fullmatch(r"[0-9a-f]{40}", base) and int(base, 16):
            diff = subprocess.run(["git", "diff", "--name-only", base, "HEAD"],
                                  cwd=root, text=True, capture_output=True)
            old = subprocess.run(["git", "show", base + ":" + groups_path],
                                 cwd=root, text=True, capture_output=True)
            if diff.returncode == 0 and old.returncode == 0:
                changed = set(diff.stdout.splitlines())
                previous = json.loads(old.stdout)
    matrix = Project(root).matrix(groups, changed, previous)
    encoded = json.dumps(matrix, separators=(",", ":"))
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a") as stream:
            stream.write("matrix=" + encoded + "\n")
            stream.write("has_work=" + str(bool(matrix["include"])).lower() + "\n")
    print(encoded)


if __name__ == "__main__":
    main()
