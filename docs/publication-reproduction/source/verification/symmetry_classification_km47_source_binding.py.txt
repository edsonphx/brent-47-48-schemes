#!/usr/bin/env python3
"""Reproduce the literal KM47 source binding, not a replacement rank witness.

Usage: python3 verification/symmetry_classification_km47_source_binding.py [original.exp]
Without an argument, fetch the exact pinned GitHub source. No dependencies.
"""
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
URL = "https://raw.githubusercontent.com/jakobmoosbauer/flips/e31a0a0f0d2577cee5da047ca7dcae0c61992e40/solutions/444-47-mod2.exp"
SHA256 = "3f7d141d494a93fd4a674bae2a31e96e413a8eaa05a224d986afd98641e8051e"
GIT_BLOB = "71d7ebf63d609ff8d441ca313a5ad83e889206ac"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def decode(data):
    require(hashlib.sha256(data).hexdigest() == SHA256, "source SHA-256 mismatch")
    require(blob(data) == GIT_BLOB, "source Git blob mismatch")
    rows = []
    for line in data.decode("ascii").splitlines():
        groups = re.fullmatch(r"\(([a1-4+]+)\)\*\(([b1-4+]+)\)\*\(([c1-4+]+)\)", line)
        require(groups is not None, "unexpected source syntax")
        term = []
        for mode, group in enumerate(groups.groups()):
            mask = 0
            for var in group.split("+"):
                require(re.fullmatch("abc"[mode] + r"[1-4][1-4]", var) is not None, "unexpected variable")
                mask ^= 1 << (4*(int(var[1])-1) + int(var[2])-1)
            term.append(mask)
        rows.append(term)
    require(len(rows) == 47, "wrong source term count")
    return rows

def literal(file, name):
    text = file.read_text(encoding="utf-8")
    m = re.search(r"def " + name + r"\s*:[^=]+:=\s*#\[(.*?)\]", text, re.S)
    require(m is not None, "Lean array not found: " + name)
    return [int(x) for x in re.findall(r"-?\d+", m.group(1))]

def main():
    if len(sys.argv) > 2:
        raise SystemExit(__doc__)
    if len(sys.argv) == 2:
        data = Path(sys.argv[1]).read_bytes()
    else:
        with urllib.request.urlopen(URL, timeout=30) as response:
            data = response.read()
    rows = decode(data)
    masks = [x for term in rows for x in term]
    source_lean = ROOT/"lean/Brent/Paper2/SymmetryClassification/KM47Source.lean"
    table_lean = ROOT/"lean/Brent/Paper2/Data/KM47.lean"
    require(masks == literal(source_lean, "cyclicRows"), "cyclic mask binding mismatch")
    direct = [(term[m] >> (4*j+i if m == 2 else 4*i+j)) & 1
              for term in rows for m in range(3) for i in range(4) for j in range(4)]
    require(direct == literal(table_lean, "km47Table"), "ordered direct coefficient mismatch")
    for i,j,k in itertools.product(range(16), repeat=3):
        lhs = sum(direct[48*s+i]*direct[48*s+16+j]*direct[48*s+32+k]
                  for s in range(47)) % 2
        require(lhs == int(i%4 == j//4 and k == 4*(i//4)+j%4), "Brent equation mismatch")
    print(json.dumps({"source_url":URL, "source_sha256":SHA256, "source_git_blob":GIT_BLOB,
                      "lean_table_git_blob":blob(table_lean.read_bytes()),
                      "ordered_terms":47, "literal_masks":141,
                      "coefficients":2256, "brent_equations":4096,
                      "third_factor_transposed":True, "term_permutation":"identity",
                      "status":"exact replay passed"}, indent=2))

if __name__ == "__main__":
    main()
