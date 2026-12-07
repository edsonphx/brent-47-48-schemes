#!/usr/bin/env python3
"""Authenticate the exact pinned AT47 NPZ and bind it to both Lean tables.

Usage: python3 verification/symmetry_classification_at47_source_binding.py [factorizations_f2.npz]
The only optional input is the original archive; no NumPy dependency.
"""
import ast
import hashlib
import io
import itertools
import json
from pathlib import Path
import re
import struct
import sys
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parents[1]
URL = "https://raw.githubusercontent.com/google-deepmind/alphatensor/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/algorithms/factorizations_f2.npz"
SHA256 = "70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da"
GIT_BLOB = "74ca8d8d9db45e59d01a2db8cd974896b6497587"
MEMBER_SHA256 = "dbb26eb19bc009a311bb69d9b10b5f33c2dd0e1f40e7e92301c9a47b2a602fd0"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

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
    require(hashlib.sha256(data).hexdigest() == SHA256, "archive SHA-256 mismatch")
    require(blob(data) == GIT_BLOB, "archive Git blob mismatch")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        require(z.namelist().count("4,4,4.npy") == 1, "ambiguous NPY member")
        member = z.read("4,4,4.npy")
    require(hashlib.sha256(member).hexdigest() == MEMBER_SHA256, "member SHA-256 mismatch")
    require(member[:8] == b"\x93NUMPY\x01\x00", "unexpected NPY version")
    n = struct.unpack_from("<H", member, 8)[0]
    header = ast.literal_eval(member[10:10+n].decode("ascii").strip())
    require(header == {"descr": "<i8", "fortran_order": False, "shape": (3,16,47)}, "unexpected NPY header")
    body = member[10+n:]
    require(len(body) == 2256*8, "wrong coefficient count")
    values = [v[0] for v in struct.iter_unpack("<q", body)]
    require(all(v in (0,1) for v in values), "nonbinary input")
    rows = [[sum(values[(m*16+j)*47+s] << j for j in range(16))
             for m in range(3)] for s in range(47)]
    source_lean = ROOT/"lean/Brent/Paper2/SymmetryClassification/AT47Source.lean"
    table_lean = ROOT/"lean/Brent/Paper2/Data/AT47.lean"
    require([x for t in rows for x in t] == literal(source_lean, "cyclicRows"), "cyclic mask binding mismatch")
    direct = [(t[m] >> (4*j+i if m == 2 else 4*i+j)) & 1
              for t in rows for m in range(3) for i in range(4) for j in range(4)]
    require(direct == literal(table_lean, "at47Table"), "ordered direct coefficient mismatch")
    for i,j,k in itertools.product(range(16), repeat=3):
        lhs = sum(direct[48*s+i]*direct[48*s+16+j]*direct[48*s+32+k]
                  for s in range(47)) % 2
        require(lhs == int(i%4 == j//4 and k == 4*(i//4)+j%4), "Brent equation mismatch")
    print(json.dumps({"source_url":URL, "source_sha256":SHA256, "source_git_blob":GIT_BLOB,
                      "member_sha256":MEMBER_SHA256, "lean_table_git_blob":blob(table_lean.read_bytes()),
                      "ordered_terms":47, "literal_masks":141, "coefficients":2256,
                      "brent_equations":4096, "term_permutation":"identity",
                      "third_factor_transposed":True, "status":"exact replay passed"}, indent=2))

if __name__ == "__main__":
    main()
