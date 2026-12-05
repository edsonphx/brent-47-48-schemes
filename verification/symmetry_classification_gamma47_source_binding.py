#!/usr/bin/env python3
"""Authenticate Gamma47-B original JSON and exact Lean ordered coefficients.

Usage: python3 verification/symmetry_classification_gamma47_source_binding.py [original.json]
"""
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
URL = "https://raw.githubusercontent.com/big-brain-zaru/FastMatrixF2/5fd32f680acf2a7708ea6a2d40d10f7e7537957c/results/records/gamma47_B_rank47.json"
SHA256 = "9433454d1178fe0314bf623b127fc9dd3f1a31ffb093cc64f5edc324437d858b"
GIT_BLOB = "6f9766cf4780347deca618bbbbd52be70c31f682"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def literal(file, name):
    m = re.search(r"def " + name + r"\s*:[^=]+:=\s*#\[(.*?)\]", file.read_text(encoding="utf-8"), re.S)
    require(m is not None, "Lean array not found: " + name)
    return [int(x) for x in re.findall(r"-?\d+", m.group(1))]

def tensor_errors(table):
    return sum(sum(table[48*s+i]*table[48*s+16+j]*table[48*s+32+k]
                   for s in range(47)) % 2 != int(i%4 == j//4 and k == 4*(i//4)+j%4)
               for i,j,k in itertools.product(range(16), repeat=3))

def main():
    if len(sys.argv) > 2:
        raise SystemExit(__doc__)
    if len(sys.argv) == 2:
        data = Path(sys.argv[1]).read_bytes()
    else:
        with urllib.request.urlopen(URL, timeout=30) as response:
            data = response.read()
    require(hashlib.sha256(data).hexdigest() == SHA256, "source SHA-256 mismatch")
    require(blob(data) == GIT_BLOB, "source Git blob mismatch")
    record = json.loads(data)
    require(record["rank"] == 47 and record["field"] == "F2" and record["format"] == [4,4,4], "source metadata")
    rows = record["scheme_bitmasks"]
    require(len(rows) == 47 and all(len(t) == 3 and all(type(x) is int and 0 <= x < 65536 for x in t) for t in rows), "source masks")
    source_lean = ROOT/"lean/Brent/Paper2/SymmetryClassification/Gamma47BSource.lean"
    table_lean = ROOT/"lean/Brent/Paper2/Data/Gamma47B.lean"
    require([x for t in rows for x in t] == literal(source_lean, "cyclicRows"), "source literal binding")
    direct = [(t[m] >> (4*j+i if m == 2 else 4*i+j)) & 1
              for t in rows for m in range(3) for i in range(4) for j in range(4)]
    expected = literal(table_lean, "gamma47BTable")
    require(direct == expected, "ordered factor mismatch")
    require(tensor_errors(direct) == 0, "Brent equation mismatch")
    bad = [(x >> j) & 1 for t in rows for x in t for j in range(16)]
    require(sum(x != y for x,y in zip(bad, expected)) == 180, "negative coordinate control")
    require(tensor_errors(bad) == 96, "negative tensor control")
    print(json.dumps({"source_url":URL, "source_sha256":SHA256, "source_git_blob":GIT_BLOB,
                      "lean_table_git_blob":blob(table_lean.read_bytes()), "ordered_terms":47,
                      "literal_masks":141, "coefficients":2256, "brent_equations":4096,
                      "term_permutation":"identity", "third_factor_transposed":True,
                      "negative_control_coordinate_errors":180, "negative_control_tensor_errors":96,
                      "status":"exact replay passed"}, indent=2))

if __name__ == "__main__":
    main()
