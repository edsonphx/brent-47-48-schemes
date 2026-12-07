#!/usr/bin/env python3
"""Reconstruct and compare the published DPS48 transport sources.

Usage: python verification/verify_transport_archive.py PUBLICATION_BUNDLE.zip
Requires SymPy. No Lean invocation, archived executable, or network access.
The result is a provenance receipt, not a Lean kernel proof.
"""
import base64
import hashlib
import itertools
import json
import re
import sys
from collections import Counter
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile

from sympy import QQ
from sympy.polys.rings import ring

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = "DPS48_ambient_marked_reduction.zip"
NESTED = "DPS48_ambient_marked_reduction/inputs/ambient-source.zip"
BASE = "agent_5_cycle_001_ambient_germ_equivalence/cycle120/transport_inputs/"
PINS = {
    ARCHIVE: "4b7e89022fa2dfbfbae6cd9c0b390e02d9dfd9fea60e0e510a2b6e5fae5fbb50",
    NESTED: "a59da6cf61e5e4d5d9feda5395cf30d18a4ae88848fb6fb291299251351915e8",
    "core-358-Q.json": "9e153f7891fe5bf3f8e61b6b5fe2b7e1d6e08f7cf47150175f68901f2c4d4b19",
    "core-transport-pade.json": "e4c2fc8807d6266d9c97a92429c7c9ca530492defa3cb47176fc08794d48827c",
}
DIGESTS = {
    "scale": "cd14a5c7d7abd3eb1f80e06a755d0f6cd7317865eed6adbfd7562deeb3b258f1",
    "common_denominator": "d135e8f05292cb8ff47f9c46d7680de57ca2f31c93e7ed941b7eaae3dd0df40d",
    "scaled_tensor": "0605f3f3f25ae09b85f799478324e80ffce108b245f26cafe7c09ac4e589924a",
    "cleared_coefficients": "c6664b08b5fb6e6dcc4ab9d855f859c26a6fe293bbca5318ced6187542e8cbc2",
}
R, *variables = ring("t0,t1,t2,t3,t4,t5", QQ)
ONE, ZERO = R.one, R.zero


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned(z, path, key):
    require(z.namelist().count(path) == 1, f"missing or duplicate member {path}")
    data = z.read(path)
    require(sha(data) == PINS[key], f"hash mismatch: {path}")
    return data


def original(bundle):
    with ZipFile(bundle) as z:
        outer = pinned(z, "characteristic-zero/archives/" + ARCHIVE, ARCHIVE)
    with ZipFile(BytesIO(outer)) as z:
        inner = pinned(z, NESTED, NESTED)
    with ZipFile(BytesIO(inner)) as z:
        core = json.loads(pinned(z, BASE + "core-358-Q.json", "core-358-Q.json"))
        pade = json.loads(pinned(z, BASE + "core-transport-pade.json", "core-transport-pade.json"))
    require(core["dim"] == 8 and len(core["tensor"]) == 512, "tensor shape")
    require(set(pade["coefficients"]) <= {str(i) for i in range(198)}, "coefficient index")

    def poly(raw):
        result = {}
        for e, c in raw:
            e = tuple(e)
            require(len(e) == 6 and all(type(i) is int and i >= 0 for i in e),
                    "invalid exponent")
            require(e not in result, "duplicate monomial")
            result[e] = QQ(c)
        return R.from_dict(result)

    def pair(raw):
        require(len(raw) == 2, "fraction shape")
        n, d = map(poly, raw)
        require(d and mark(d), "original denominator vanishes")
        return n, d

    sc, sd = pair(pade["scaling"])
    require(sd == ONE, "scaling is not a polynomial")
    tensor = [pair(x) for x in core["tensor"]]
    coeff = [pair(pade["coefficients"].get(str(i), [[], [[[0]*6, "1"]]]))
             for i in range(198)]
    common = ONE
    for _, d in coeff:
        common = divide(common * d, common.gcd(d)).monic()
    return sc, common, tensor, coeff


def mark(p):
    return sum(p.values(), QQ.zero)


def divide(n, d):
    q, r = divmod(n, d)
    require(not r, "non-exact polynomial division")
    return q


def unpack_lean():
    parts = []
    for i in range(8):
        path = ROOT / f"lean/Brent/Paper2/Archive/Transport/Packed{i}.lean"
        matches = re.findall(rf'def packed{i} : String := "([A-Za-z0-9+/=]+)"',
                             path.read_text())
        require(len(matches) == 1, f"invalid packed block {i}")
        parts.append(matches[0])
    a = base64.b64decode("".join(parts), validate=True)
    require(len(a) == 12263, "compressed payload size")
    raw = bytearray()
    i = 0
    while i < len(a):
        token = a[i]
        i += 1
        if token < 128:
            require(i + token <= len(a), "truncated literal")
            raw.extend(a[i:i + token])
            i += token
        else:
            require(i + 2 <= len(a), "truncated backreference")
            distance = 256*a[i] + a[i+1]
            i += 2
            require(0 < distance <= len(raw), "invalid backreference")
            for _ in range(token - 124):
                raw.append(raw[-distance])
        require(len(raw) <= 32892, "decoded payload overflow")
    require(len(raw) == 32892, "decoded payload size")
    require(sha(raw) == "34b5dd139af107e3061981a0d5899ba70ebf25d47fecdc5bf53cf0414d668998",
            "decoded source digest")
    lines = raw.decode("ascii").split("\n")
    require(len(lines) == 981, "decoded line count")
    require(all(lines[i] == "" for i in (266, 779, 978)), "section delimiters")
    digits = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"

    def number(s):
        n = 0
        for ch in s:
            require(ch in digits, "invalid base64 numeral")
            n = 64*n + digits.index(ch)
        return n

    def signed(n):
        return n//2 if n%2 == 0 else -(n//2+1)

    def polynomial(line):
        terms = {}
        for t in filter(None, line.split(".")):
            require(len(t) >= 4, "invalid polynomial token")
            n = number(t[:3])
            require(n < 8**6, "invalid encoded exponent")
            e = tuple(n//8**i % 8 for i in range(6))
            require(e not in terms, "duplicate dictionary exponent")
            terms[e] = QQ(signed(number(t[3:])))
        return R.from_dict(terms)

    dictionary = [polynomial(line) for line in lines[:266]]
    require(sum(map(len, dictionary)) == 4756, "dictionary monomial count")

    def indices(s):
        require(len(s)%2 == 0, "invalid factor width")
        ids = [number(s[i:i+2]) for i in range(0, len(s), 2)]
        require(all(0 <= i < 266 for i in ids), "factor index")
        return ids

    def fraction(line):
        fields = line.split(".")
        require(len(fields) == 4, "fraction field count")
        a,b,c,d = fields
        denominator = number(b)
        require(denominator > 0, "invalid scalar denominator")
        return QQ(signed(number(a)), denominator), indices(c), indices(d)

    def expand(q, ids):
        p = R.ground_new(q)
        for i in ids:
            p *= dictionary[i]
        return p

    def expanded(f):
        q, n, d = f
        p, den = expand(q,n), expand(QQ.one,d)
        require(mark(den), "Lean denominator vanishes")
        return p, den

    def cleared(s, f):
        qs, ns, ds = s
        q, n, d = f
        require(not ds, "nonpolynomial clearing scale")
        factors = Counter(ns+n)
        for i in d:
            require(factors[i] > 0, "invalid factor cancellation")
            factors[i] -= 1
        return expand(qs*q, list(factors.elements()))

    tensor = list(map(fraction, lines[267:779]))
    coeff = list(map(fraction, lines[780:978]))
    sf, cf = fraction(lines[979]), fraction(lines[980])
    sc, sd = expanded(sf)
    common, cd = expanded(cf)
    require(sd == cd == ONE, "clearing factor denominator")
    return (sc, common, list(map(expanded, tensor)), list(map(expanded, coeff)),
            [cleared(sf,x) for x in tensor], [cleared(cf,x) for x in coeff])


def digest(ps):
    def canon(p):
        return ";".join(sorted(",".join(map(str,e))+":"+str(c)
                               for e,c in p.items() if c))
    return sha("\n".join(map(canon, ps)).encode("ascii"))


def main(bundle):
    sc, common, tensor, coeff = original(bundle)
    ts = [divide(sc*n,d) for n,d in tensor]
    cs = [n*divide(common,d) for n,d in coeff]
    lsc, lc, lt, lv, lts, lcs = unpack_lean()
    require(sc == lsc and common == lc, "clearing polynomial mismatch")
    require(mark(sc) == 1 and mark(common) == -8, "marked clearing values")
    for label, a, b in (("tensor", tensor, lt), ("vector", coeff, lv)):
        require(len(a) == len(b), label + " fraction count")
        for i, ((n,d),(m,e)) in enumerate(zip(a,b)):
            require(n*e == m*d, f"{label} rational function mismatch {i}")
    require(ts == lts and cs == lcs, "cleared polynomial mismatch")
    groups = {"scale":[sc], "common_denominator":[common],
              "scaled_tensor":ts, "cleared_coefficients":cs}
    hashes = {name:digest(ps) for name,ps in groups.items()}
    require(hashes == DIGESTS, "canonical polynomial digest mismatch")

    def idx(e):
        return 64*e[0]+8*e[1]+e[2]

    derivatives = [[p.diff(x) for p in ts] for x in variables]
    for e in itertools.product(range(8), repeat=3):
        k = idx(e)
        error = common * derivatives[2][k]
        for m in range(3):
            for j in range(8):
                a = cs[64*m+8*e[m]+j]
                if a:
                    error -= a*ts[idx(e[:m]+(j,)+e[m+1:])]
        for i in range(6):
            if i != 2 and cs[192+i]:
                error -= cs[192+i]*derivatives[i][k]
        require(not error, f"differential identity mismatch {e}")

    print(json.dumps({
        "archive_hashes":PINS,
        "canonical_polynomial_digests":hashes,
        "monomial_counts":{k:sum(map(len,v)) for k,v in groups.items()},
        "tensor_rational_functions":512,
        "vector_rational_functions":198,
        "exact_differential_identities":512,
        "lean_kernel_receipt":False,
    },indent=2))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(Path(sys.argv[1]))
