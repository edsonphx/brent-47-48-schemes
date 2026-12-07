#!/usr/bin/env python3
"""Check Tomar's published numeric table against the exact ordered Lean tables.

Usage: python3 verification/symmetry_classification_tomar_appendix_binding.py [main.tex]
Fetches Hexagon v2 source if no local file is provided. No third-party modules.
"""
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
URL = "https://hexagonmath.org/api/v1/works/2611.00375v2/source?path=main.tex"
CANONICAL_SHA256 = "c8755690828104be6864272f77c4ae8cbcb2bd8c6c3c984f21f6c39482b1667e"
NAMES = ["AT47","KM47","C3","C4","C5"]
DECLS = ["at47Table","km47Table","c3Table","c4Table","c5Table"]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def literal(file, name):
    m = re.search(r"def " + name + r"\s*:[^=]+:=\s*#\[(.*?)\]", file.read_text(encoding="utf-8"), re.S)
    require(m is not None, "Lean array not found: " + name)
    return [int(x) for x in re.findall(r"-?\d+", m.group(1))]

def parse(source):
    require(source.count(r"\label{tab:schemes}") == 1, "ambiguous published table")
    section = source.split(r"\label{tab:schemes}", 1)[1].split(r"\end{tabular}", 1)[0]
    rows = []
    for line in section.splitlines():
        m = re.match(r"\s*(\d+)\s*&", line)
        if m is None:
            continue
        index = int(m.group(1))
        vals = re.findall(r"\\texttt\{([0-9a-fA-F]{4})\}", line)
        require(index == len(rows) and len(vals) == 15, "unexpected row " + str(index))
        rows.append([int(x, 16) for x in vals])
    require(len(rows) == 47, "wrong row count")
    canonical = "".join(" ".join(f"{v:04x}" for v in row) + "\n" for row in rows).encode("ascii")
    require(hashlib.sha256(canonical).hexdigest() == CANONICAL_SHA256, "canonical numeric SHA-256 mismatch")
    return rows

def main():
    if len(sys.argv) > 2:
        raise SystemExit(__doc__)
    if len(sys.argv) == 2:
        source = Path(sys.argv[1]).read_text(encoding="utf-8")
    else:
        with urllib.request.urlopen(URL, timeout=30) as response:
            source = response.read().decode("utf-8")
    rows = parse(source)
    receipt = json.loads((ROOT/"verification/symmetry-classification-tomar-appendix-transcription.json").read_text())
    require(rows == [row["masks"] for row in receipt["rows"]], "transcription mismatch")
    result = {}
    for col, (name, decl) in enumerate(zip(NAMES, DECLS)):
        cyclic = [row[3*col:3*col+3] for row in rows]
        masks = [x for row in cyclic for x in row]
        source_lean = ROOT/"lean/Brent/Paper2/SymmetryClassification/TomarAppendix"/(name+".lean")
        table_lean = ROOT/"lean/Brent/Paper2/Data"/(name+".lean")
        require(masks == literal(source_lean, "cyclicRows"), name + " source literal mismatch")
        if name in ("AT47", "KM47"):
            primary = ROOT/"lean/Brent/Paper2/SymmetryClassification"/(name+"Source.lean")
            require(masks == literal(primary, "cyclicRows"), name + " primary source mismatch")
        direct = [(term[m] >> (4*j+i if m == 2 else 4*i+j)) & 1
                  for term in cyclic for m in range(3) for i in range(4) for j in range(4)]
        require(direct == literal(table_lean, decl), name + " ordered coefficient mismatch")
        for i,j,k in itertools.product(range(16), repeat=3):
            lhs = sum(direct[48*s+i]*direct[48*s+16+j]*direct[48*s+32+k] for s in range(47)) % 2
            require(lhs == int(i%4 == j//4 and k == 4*(i//4)+j%4), name + " Brent equation mismatch")
        result[name] = {"terms":47, "coefficients":2256, "brent_equations":4096, "status":"exact replay passed"}
    print(json.dumps({"source_url":URL, "canonical_numeric_sha256":CANONICAL_SHA256,
                      "tables":result, "original_zip_authenticated":False}, indent=2))

if __name__ == "__main__":
    main()
