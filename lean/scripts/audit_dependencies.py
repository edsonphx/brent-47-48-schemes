#!/usr/bin/env python3
"""Conservative source-level dependency audit (no Lean/Lake).

Find project-qualified references whose definitions are not imported,
potential misspellings within known project namespaces, and declarations
mentioning a selected outstanding hypothesis. Findings are review leads,
not elaboration results; Lean notation, aliases and generated declarations
are not fully parsed.
"""
import argparse
from collections import defaultdict, deque
from pathlib import Path
import re
import tempfile
from audit_lean import mask

WORD = r"[\w'₀-₉]+"
QUAL = re.compile(r"(?<![\w.'])" + WORD + r"(?:\." + WORD + r")+")
DECL = re.compile(
    r"^(?:(?:noncomputable|private|protected|unsafe|partial|public)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|axiom)"
    r"\s+(" + WORD + r"(?:\." + WORD + r")*)"
)
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta)\s+)*import[ \t]+([^\n]+)", re.M)

def suffixes(name, min_parts=2):
    p = name.split(".")
    return [".".join(p[i:]) for i in range(len(p)-min_parts+1)]

def parse(path):
    src, _, _ = mask(path.read_text(encoding="utf-8"))
    imports = [m for line in IMPORT.findall(src) for m in line.split()]
    declarations, scopes = [], []
    lines = src.splitlines()
    for n, line in enumerate(lines, 1):
        # Lean commands are normally at column zero. Avoid tactic-level 'end'.
        ns = re.match(r"^namespace\s+([\w.'₀-₉]+)", line)
        if ns:
            scopes.append(("namespace", ns[1]))
            continue
        if re.match(r"^(?:(?:noncomputable|public)\s+)?section\b|^mutual\b", line):
            scopes.append(("section", ""))
            continue
        if re.match(r"^end(?:\s|$)", line):
            if scopes:
                scopes.pop()
            continue
        d = DECL.match(line)
        if d:
            name = d[1]
            prefix = ".".join(s for k, s in scopes if k == "namespace")
            full = name.removeprefix("_root_.") if name.startswith("_root_.") else (
                prefix + "." + name if prefix else name
            )
            declarations.append((full, n))
    return imports, declarations, lines

def inspect(root, entry, tracked, all_modules=False):
    paths = {".".join(p.relative_to(root).with_suffix("").parts): p
             for p in root.rglob("*.lean")
             if not any(x.startswith(".") for x in p.relative_to(root).parts)}
    if entry not in paths:
        raise SystemExit("Missing entry module: " + entry)
    parsed = {m: parse(p) for m, p in paths.items()}
    graph = {m: [i for i in rec[0] if i in paths] for m, rec in parsed.items()}
    cache = {}
    def closure(m):
        if m not in cache:
            todo, seen = [m], set()
            while todo:
                cur = todo.pop()
                if cur not in seen:
                    seen.add(cur)
                    todo.extend(graph[cur])
            cache[m] = seen
        return cache[m]
    index, namespaces = defaultdict(set), defaultdict(set)
    for mod, (_, ds, _) in parsed.items():
        for full, n in ds:
            for key in suffixes(full):
                index[key].add((mod, full, n))
            parts = full.split(".")
            for i in range(1, len(parts)):
                ns = ".".join(parts[:i])
                for key in suffixes(ns, 1):
                    namespaces[key].add(ns)
    # Only inspect prefixes of namespaces actually declared in this repository.
    # Unknown Mathlib identifiers are deliberately out of scope.
    missing, suspicious, hypotheses = set(), set(), []
    targets = set(paths) if all_modules else closure(entry)
    tracked_rx = re.compile(r"(?<![\w'])" + re.escape(tracked) + r"(?![\w'])")
    for mod in sorted(targets):
        _, ds, lines = parsed[mod]
        visible = closure(mod)
        local = {n for _, n in ds}
        owner = {}
        for k, (full, start) in enumerate(ds):
            end = ds[k+1][1] if k+1 < len(ds) else len(lines)+1
            # Declaration signature only: stop at the first ':=' or ' where'.
            signature = "\n".join(lines[start-1:end-1])
            signature = re.split(r":=|\bwhere\b", signature, maxsplit=1)[0]
            if tracked_rx.search(signature):
                hypotheses.append((full, mod, start))
            for n in range(start, end):
                owner[n] = full
        for n, line in enumerate(lines, 1):
            if n in local or re.match(r"^\s*(?:import|namespace|open|end)\b", line):
                continue
            for match in QUAL.finditer(line):
                token = match[0]
                parts = token.split(".")
                # A structure field can follow a declared constant. Resolve
                # the longest known prefix, not just the entire token.
                found = set()
                for i in range(len(parts), 1, -1):
                    found = index.get(".".join(parts[:i]), set())
                    if found:
                        break
                if found:
                    if not any(loc[0] in visible for loc in found):
                        # All suffix matches are outside the import closure.
                        missing.add((mod, n, token, tuple(sorted({x[0] for x in found}))))
                    continue
                prefix = ".".join(parts[:-1])
                # Only flag an exact known namespace prefix; no field chains
                # on arbitrary local values, tactics or external libraries.
                if prefix in namespaces:
                    suspicious.add((mod, n, token))
    def loc(mod, n):
        return f"{paths[mod].relative_to(root)}:{n}"
    print(f"Entry: {entry} | modules indexed: {len(paths)} | audited: {len(targets)}")
    print(f"\nPotential missing imports ({len(missing)}):")
    for mod, n, token, choices in sorted(missing):
        print(f"  {loc(mod,n)}: {token}")
        print("    candidate imports: " + ", ".join(choices))
    print(f"\nUnresolved project-qualified names ({len(suspicious)}):")
    for mod, n, token in sorted(suspicious):
        print(f"  {loc(mod,n)}: {token}")
    print(f"\nDeclarations explicitly mentioning {tracked} ({len(hypotheses)}):")
    for name, mod, n in sorted(hypotheses):
        print(f"  {name} [{loc(mod,n)}]")
    print("\nHeuristic audit: implicit arguments, theorem types, proof validity,")
    print("generated declarations and exact semantic dependencies require Lean.")
    return missing, suspicious, hypotheses

def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "Brent").mkdir()
        (root / "Brent.lean").write_text(
            "import Brent.A\nnamespace Brent\n"
            "theorem final (h : A.ReceivingCompatible) : True := by\n"
            "  exact B.result\n"
            "theorem other : True := by\n  exact A.typo\nend Brent\n",
            encoding="utf-8")
        (root / "Brent/A.lean").write_text(
            "namespace Brent.A\ndef ReceivingCompatible := True\nend Brent.A\n",
            encoding="utf-8")
        (root / "Brent/B.lean").write_text(
            "namespace Brent.B\ntheorem result : True := by trivial\nend Brent.B\n",
            encoding="utf-8")
        m, s, h = inspect(root, "Brent", "ReceivingCompatible")
        assert any(x[2] == "B.result" for x in m)
        assert any(x[2] == "A.typo" for x in s)
        assert any(x[0] == "Brent.final" for x in h)
        print("Fixture checks passed.")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", nargs="?", type=Path,
                   default=Path(__file__).resolve().parents[1])
    p.add_argument("--entry", default="Brent.Paper2.Geometry.MovingCoreDimensionTransfer")
    p.add_argument("--hypothesis", default="ReceivingCompatible")
    p.add_argument("--all", action="store_true")
    p.add_argument("--self-test", action="store_true")
    a = p.parse_args()
    if a.self_test:
        self_test()
    else:
        inspect(a.root.resolve(), a.entry, a.hypothesis, a.all)

if __name__ == "__main__":
    main()
