#!/usr/bin/env python3
"""Fail-closed, source-only scheduler inventory for the active Lean tree.

Never invoke Lean or Lake. By default validate retirement and print a summary.
--paths / --modules emit one active source path / module per line, respectively,
only after all retirement and direct-import checks have passed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = "docs/legacy-certificates/packed-elimination/manifest.json"
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import(?:\s+(.*))?$")


def imports(path):
    """Read only the Lean header, ignoring nested block and line comments."""
    depth = 0
    pending = False
    with path.open(encoding="utf-8") as stream:
        for raw in stream:
            line = []
            i = 0
            while i < len(raw):
                pair = raw[i:i+2]
                if depth:
                    if pair == "/-":
                        depth += 1
                        i += 2
                    elif pair == "-/":
                        depth -= 1
                        i += 2
                    else:
                        i += 1
                elif pair == "/-":
                    depth += 1
                    line.append(" ")
                    i += 2
                elif pair == "--":
                    break
                else:
                    line.append(raw[i])
                    i += 1
            text = "".join(line).strip()
            if not text:
                continue
            if pending:
                rest = text
                pending = False
            elif text in ("module", "prelude"):
                continue
            else:
                m = IMPORT.fullmatch(text)
                if not m:
                    return
                rest = (m.group(1) or "").strip()
            if not rest:
                pending = True
                continue
            parts = rest.split()
            if parts[0] == "all":
                parts = parts[1:]
            if not parts:
                pending = True
                continue
            yield from parts
    if pending or depth:
        raise ValueError(f"Unterminated Lean import header: {path}")


def module(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def inventory(root):
    entries = json.loads((root / MANIFEST).read_text())["entries"]
    if not entries:
        raise ValueError("Empty retirement manifest")
    retired = set()
    seen = set()
    errors = []
    for e in entries:
        source = e["source"]
        archive = e["archive"]
        if (source in seen or not source.startswith("lean/") or not source.endswith(".lean")
                or archive != "docs/legacy-certificates/packed-elimination/" + source + ".txt"):
            raise ValueError(f"Invalid retirement record: {source}")
        seen.add(source)
        if (root / archive).is_file():
            data = (root / archive).read_bytes()
            if len(data) != e["bytes"] or blob_id(data) != e["blob"]:
                errors.append(f"Archived blob changed: {archive}")
        else:
            errors.append(f"Missing archived blob: {archive}")
        if e["replacement"]:
            if not (root / source).is_file():
                errors.append(f"Missing compatibility source: {source}")
            elif blob_id((root / source).read_bytes()) == e["blob"]:
                errors.append(f"Legacy compatibility source restored: {source}")
        else:
            retired.add(module(source))
            if (root / source).exists():
                errors.append(f"Retired source restored: {source}")
    paths = []
    # Check the worktree, not only tracked Git files: stale copied-in sources
    # must not slip into an all-source scheduler. Never descend into .lake.
    for directory, dirs, files in os.walk(root / "lean"):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            path = Path(directory) / name
            rel = path.relative_to(root).as_posix()
            paths.append(rel)
            for dep in imports(path):
                if dep in retired:
                    errors.append(f"Active import of retired module: {rel}: {dep}")
    if errors:
        raise ValueError("\n".join(errors))
    return sorted(paths), len(retired)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--check", action="store_true")
    flags.add_argument("--paths", action="store_true")
    flags.add_argument("--modules", action="store_true")
    args = parser.parse_args()
    try:
        paths, retired = inventory(ROOT)
    except (OSError, ValueError, KeyError) as exc:
        print(str(exc), file=sys.stderr)
        return 1
    if args.paths:
        print("\n".join(paths))
    elif args.modules:
        print("\n".join(map(module, paths)))
    else:
        print(f"Active Lean sources: {len(paths)}; retired replay modules excluded: {retired}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
