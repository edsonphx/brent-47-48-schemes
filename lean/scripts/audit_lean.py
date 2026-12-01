#!/usr/bin/env python3
"""Fast, dependency-free Lean source audit; does not invoke Lean or Lake.

Default: audit the transitive imports of Brent.lean.
--all also audits experimental modules; unreachable modules are informational.
Duplicate declarations are heuristic warnings, not elaboration errors.
"""
import argparse
import collections
import re
import sys
from pathlib import Path

# Keep newlines and character offsets while ignoring nested comments and strings.
def mask(src):
    token = re.compile(r'/\-|\-/|--|"|\\.')
    out = list(src)
    i, depth, string = 0, 0, False
    while i < len(src):
        m = token.search(src, i)
        j = m.start() if m else len(src)
        if depth or string:
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
        if not m:
            break
        t = m.group()
        end = m.end()
        hide = bool(depth or string)
        if depth:
            if t == "/-":
                depth += 1
            elif t == "-/":
                depth -= 1
        elif string:
            if t == '"':
                string = False
        elif t == "/-":
            depth, hide = 1, True
        elif t == "--":
            end = src.find("\n", j)
            if end < 0:
                end = len(src)
            hide = True
        elif t == '"':
            string, hide = True, True
        if hide:
            for k in range(j, end):
                if out[k] != "\n":
                    out[k] = " "
        i = end
    return "".join(out), depth, string

IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)", re.M)
NAME = r"[\w'.₀-₉]+"
DECL = re.compile(r"^(?:(?:@\[[^\]]*\]|noncomputable|protected|unsafe|partial|opaque|public)\s+)*(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|axiom)\s+(" + NAME + r")")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|native_decide!)\b|^\s*(?:private\s+|public\s+)?axiom\s+", re.M)

def decls(clean):
    scope = []
    for n, line in enumerate(clean.splitlines(), 1):
        m = re.match(r"^namespace\s+(" + NAME + ")", line)
        if m:
            scope.append(("namespace", m[1]))
            continue
        if re.match(r"^(?:(?:noncomputable|public)\s+)?section\b|^mutual\b", line):
            scope.append(("other", ""))
            continue
        if re.match(r"^end(?:\s|$)", line):
            if scope:
                scope.pop()
            continue
        m = DECL.match(line)
        if m:
            name = m[1]
            prefix = [s for kind, s in scope if kind == "namespace"]
            full = ".".join(prefix + [name])
            yield (full.removeprefix("_root_.") if not name.startswith("_root_.")
                   else name.removeprefix("_root_.")), n

def audit(root, all_modules=False):
    files = {".".join(p.relative_to(root).with_suffix("").parts): p
             for p in root.rglob("*.lean")
             if not any(x.startswith(".") for x in p.relative_to(root).parts)}
    if "Brent" not in files:
        raise SystemExit(f"Brent.lean not found in {root}")
    clean, graph, lex = {}, {}, {}
    for mod, p in files.items():
        src, depth, string = mask(p.read_text(encoding="utf-8"))
        clean[mod] = src
        lex[mod] = (depth, string)
        graph[mod] = [(target, src.count("\n", 0, m.start()) + 1)
                      for m in IMPORT.finditer(src)
                      for target in m[1].split()]
    seen, active, errors, warnings = set(), [], [], []
    def visit(mod):
        if mod in active:
            errors.append("IMPORT CYCLE: " + " -> ".join(active[active.index(mod):] + [mod]))
            return
        if mod in seen:
            return
        seen.add(mod)
        active.append(mod)
        direct = set()
        for target, line in graph[mod]:
            loc = f"{files[mod].relative_to(root)}:{line}"
            if target in direct:
                warnings.append(f"{loc}: repeated import {target}")
            direct.add(target)
            if target in files:
                visit(target)
            elif target == "Brent" or target.startswith("Brent."):
                errors.append(f"{loc}: missing local import {target}")
        active.pop()
    visit("Brent")
    reachable = len(seen)
    if all_modules:
        for mod in sorted(files):
            visit(mod)
    names = collections.defaultdict(list)
    for mod in sorted(seen):
        p = files[mod].relative_to(root)
        src = clean[mod]
        if any(lex[mod]):
            errors.append(f"{p}: unterminated comment/string (check manually)")
        for m in FORBIDDEN.finditer(src):
            line = src.count("\n", 0, m.start()) + 1
            errors.append(f"{p}:{line}: prohibited token {m[0].strip()}")
        for name, line in decls(src):
            names[name].append(f"{p}:{line}")
    for name, locations in sorted(names.items()):
        if len(locations) > 1:
            warnings.append(f"possible duplicate {name}: " + ", ".join(locations))
    print(f"Modules: {len(files)} | root reachable: {reachable} | audited: {len(seen)}")
    print(f"Named declarations (heuristic): {sum(map(len, names.values()))}")
    for issue in sorted(set(errors)):
        print("ERROR:", issue)
    for issue in sorted(set(warnings)):
        print("WARN: ", issue)
    print(f"{len(set(errors))} errors; {len(set(warnings))} warnings.")
    print("Static audit only: no elaboration, type checking or kernel verification.")
    return bool(errors)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", nargs="?", type=Path, default=Path(__file__).resolve().parents[1])
    p.add_argument("--all", action="store_true", help="include modules outside Brent.lean")
    a = p.parse_args()
    sys.exit(audit(a.root.resolve(), a.all))

if __name__ == "__main__":
    main()
