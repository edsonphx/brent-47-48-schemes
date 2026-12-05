#!/usr/bin/env python3
"""Exact independent comparison of the compact Lean four-slot correction
against the original authenticated publication archive.

Usage: python verification/four_slot_correction_source_binding.py BUNDLE.zip
Standard library only. Does not execute any archived program or invoke Lean.
The factor-product transcription is tied to the pinned Lean data and evaluator.
It is an external provenance check, not a mathematical proof oracle.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parent.parent
BUNDLE_SHA256 = "ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992"
ARCHIVE_SHA256 = "3291e51e191407a074c78f1258c9ceca58ae75a3d5dd1845b3d9ce725bd234d8"
FILES = [
    "d9e3ae53c92cf2eaf72739b9e41e197b32b3e4f8135c60f07306e6f0e60e6244",
    "aad2db38caa2276424a3ac5c1717298e7b2056283f84e0213f62c6834ca680a8",
    "53a4b164994283456d2e3176d764fb02d0ff2006304aa876f873660d40a8b1d2",
    "372a161f00805c0869cf5e3881edb2e9a3017084ea0a53a3b8e7d4e919c6aa1e",
]
LEAN = "lean/Brent/Paper2/Nonlinear/"
PINS = {
    LEAN + "EtaEncodedData.lean": "8537f50597a9d790e63f7baf597f2ce8ca6ea5af",
    LEAN + "EtaCorrectionData.lean": "1f4376a15560f3f06fc02807dbcf3c99f7ec809f",
}
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
ZERO = (0, 0, 0, 0)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_pinned(path):
    data = (ROOT / path).read_bytes()
    blob = hashlib.sha1(("blob %d\0" % len(data)).encode("ascii") + data).hexdigest()
    require(blob == PINS[path], "Lean source changed: " + path)
    return data


def constant(c):
    return {ZERO: c} if c else {}


def variable(i):
    return {tuple(int(i == j) for j in range(4)): 1}


def scale(p, c):
    return {k: v*c for k,v in p.items() if v*c}


def add(*polys):
    out = {}
    for p in polys:
        for k,c in p.items():
            out[k] = out.get(k, 0) + c
            if not out[k]:
                del out[k]
    return out


def mul(*polys):
    p = constant(1)
    for q in polys:
        out = {}
        for a,x in p.items():
            for b,y in q.items():
                k = tuple(i+j for i,j in zip(a,b))
                out[k] = out.get(k, 0) + x*y
                if not out[k]:
                    del out[k]
        p = out
    return p


def decode(text, name, dimension=4):
    match = re.search(r'^def ' + name + r' := "([^"]+)"$', text, re.M)
    require(match is not None, "missing encoded polynomial " + name)
    out = {}
    for s in match[1].split("."):
        require(len(s) >= dimension+1 and all(c in ALPHABET for c in s), "bad encoding")
        k = tuple(ALPHABET.index(c) for c in s[:dimension])
        v = 0
        for c in s[dimension:]:
            v = 64*v + ALPHABET.index(c)
        v = v//2 if v % 2 == 0 else -(v//2+1)
        require(k not in out and v != 0, "duplicate or zero monomial")
        out[k] = v
    return out


def lean_pairs(text):
    # Exact transcription of factors and slot in pinned EtaCorrectionData.
    A,T,z,w = map(variable, range(4))
    C = constant
    f = [
        add(T,C(-1)), add(T,C(1)), add(z,w), add(z,C(2)), w,
        add(mul(add(A,scale(T,-1)),z),scale(T,-2)),
        add(mul(add(A,scale(T,-1)),z),scale(A,2)),
        decode(text,"f7"), add(z,C(1)), decode(text,"f9"),
        decode(text,"f10"), A,
        add(mul(add(T,C(1)),z),C(2)),
        add(mul(add(T,C(1)),z),scale(T,2)),
        add(A,scale(T,-1)), add(A,T),
        decode(text,"f16"), decode(text,"f17"), decode(text,"f18"),
    ]
    def product(*indices):
        return mul(*(f[i] for i in indices))
    d,da = product(8,9),product(8,9,11)
    a0 = product(0,1,2,3,4,5,6,7)
    a1 = scale(product(12,2,3,13,4,14,15,7),-1)
    aa = [a0,a1,scale(a1,-1),scale(a0,-1)]
    bb = [scale(product(*is_),-1) for is_ in
          [(1,5,10,7),(12,14,16,7),(13,14,17,7),(1,6,18,7)]]
    cc = [product(*is_) for is_ in
          [(1,3,2,2,5,6,6,7),(12,3,2,2,14,5,6,7),
           (3,13,2,2,14,5,6,7),(1,3,2,2,6,5,5,7)]]
    return [[(a,d),(bb[i],d),(cc[i],da),(scale(a,-1),d)]
            for i,a in enumerate(aa)]


def archive_pairs(data):
    lines = iter(data.decode("ascii").splitlines())
    def poly():
        n = int(next(lines))
        require(n >= 0,"negative term count")
        p = {}
        for _ in range(n):
            s,r,A,T,z,w,extra,c = map(int,next(lines).split())
            k = A,T,z,w
            require(s == r == extra == 0 and min(k) >= 0 and c != 0 and k not in p,
                    "unexpected archive coordinate or duplicate")
            p[k] = c
        return p
    pairs = [(poly(),poly()) for _ in range(4)]
    require(next(lines,None) is None,"unconsumed archive data")
    return pairs


def normalize(pair):
    n,d = pair
    require(bool(d),"zero denominator")
    sign = 1 if d[max(d)] > 0 else -1
    return scale(n,sign),scale(d,sign)


def digest(p):
    return sha("".join(",".join(map(str,k))+":"+str(v)+"\n"
                       for k,v in sorted(p.items())).encode("ascii"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle",type=Path)
    args = parser.parse_args()
    with args.bundle.open("rb") as f:
        require(hashlib.file_digest(f,"sha256").hexdigest() == BUNDLE_SHA256,
                "publication bundle hash mismatch")
    sources = {p:read_pinned(p) for p in PINS}
    expanded = lean_pairs(sources[LEAN+"EtaEncodedData.lean"].decode("utf8"))
    rows = []
    with zipfile.ZipFile(args.bundle) as bundle:
        name = "characteristic-zero/archives/DPS48_four_slot_provenance_audit.zip"
        data = bundle.read(name)
        require(sha(data) == ARCHIVE_SHA256,"nested archive hash mismatch")
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            for i in range(4):
                member = "DPS48_four_slot_provenance_audit/inputs/eta-original/%d.txt" % i
                raw = archive.read(member)
                require(sha(raw) == FILES[i],"original slot file hash mismatch")
                original = archive_pairs(raw)
                for j in range(4):
                    a,b = normalize(expanded[i][j]),normalize(original[j])
                    require(a == b,"exact coefficient mismatch at slot %d entry %d" % (i,j))
                    rows.append({"slot":i,"entry":j,"source_sha256":FILES[i],
                                 "numerator_terms":len(a[0]),"denominator_terms":len(a[1]),
                                 "numerator_sha256":digest(a[0]),"denominator_sha256":digest(a[1])})
            member = "DPS48_four_slot_provenance_audit/inputs/c195/upstream/adj_input.txt"
            raw = archive.read(member)
            require(sha(raw) == "b757bb3d060371665b4ecdab37c5bb36974e8ac5a492dab63da64f324ceee76e",
                    "adjugate input hash mismatch")
            lines = iter(raw.decode("ascii").splitlines())
            polys = []
            while (count := next(lines,None)) is not None:
                p = {}
                for _ in range(int(count)):
                    *k,v = map(int,next(lines).split())
                    k = tuple(k)
                    require(len(k)==7 and min(k)>=0 and k not in p and v!=0,
                            "invalid adjugate monomial")
                    p[k] = v
                polys.append(p)
            require(len(polys)==19,"adjugate input inventory changed")
            require(all(k[-1]==0 for k in polys[-1]),"denominator depends on pencil variable")
            denominator = {k[:-1]:v for k,v in polys[-1].items()}
            require(denominator == decode(sources[LEAN+"EtaEncodedData.lean"].decode("utf8"),
                                           "denomData",6),
                    "exact common adjugate denominator mismatch")
            require(len(denominator)==332,"unexpected denominator inventory")
    print(json.dumps({"scope":"Exact original four-slot numerator/denominator correspondence; not independent derivation of eta from the donor equations, or kernel acceptance",
                      "bundle_sha256":BUNDLE_SHA256,"nested_archive_sha256":ARCHIVE_SHA256,
                      "lean_blobs":PINS,"entries":rows,"rational_entries":len(rows),
                      "coefficient_terms":sum(x["numerator_terms"]+x["denominator_terms"] for x in rows),
                      "common_adjugate_denominator_terms":len(denominator),
                      "common_adjugate_denominator_sha256":digest(denominator),
                      "mismatches":0},indent=2))


if __name__ == "__main__":
    main()
