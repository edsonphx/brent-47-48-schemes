#!/usr/bin/env python3
"""Authenticate Tomar's original ZIP and independently check its five tables.
No archived code, Lean, CI, or external packages are executed.
Usage: python3 verification/verify_tomar_source.py ARCHIVE [CHECKOUT]
"""
import hashlib
import json
import re
import sys
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
from zipfile import ZipFile

ARCHIVE = "6a7673fd10dff805ec5ffd9a42a468cfd09386753d02649f08707ac5e2454572"
TABLES = {
    "AT47": ("at47", 278, "04e9be7663d2a3ccddbb4c83e6ac0e8ec675ace2", "8fea724272a5153f0ae353ece6b79bbe756f66f574a0fe09751410e54914a5d4"),
    "KM47": ("km47", 276, "20055198a985a458a202bb617d70accef92b7cc3", "d1de2e550eb5050389a8b7b6c83576853fabbc8cde082fe2a11c6f290f78d6c7"),
    "C3": ("c3_47", 272, "e2d8d37db394dc67832732a3f5e0e621a9dccdea", "604160b2e611022f3fa268005234272c4ebdb622faaa9bec455240b00fb2be91"),
    "C4": ("c4_47", 282, "f7dc1ff711dec7030cf4f0f2c532273ef16b1400", "70e3b2b99c2a990be356acbf4255f1b759de7723a8a1635662f5555baa25bed6"),
    "C5": ("c5_47", 274, "121637a1eb4844985a694d4f3056ac1d56c8816e", "7c586afcf0326e0a5ee64356bbd772244d2d41baa0a49e48ab56cfe42e4f8aae"),
}

def check(ok, message):
    if not ok:
        raise ValueError(message)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def manifest(z, name, count):
    root = name.rsplit("/", 1)[0] + "/"
    seen = set()
    for line in z.read(name).decode().splitlines():
        h, p = line.split(None, 1)
        p = p.strip().removeprefix("*").removeprefix("./")
        check(p not in seen and re.fullmatch("[a-f0-9]{64}", h), "manifest record")
        check(sha(z.read(root+p)) == h, p)
        seen.add(p)
    check(len(seen) == count, "manifest count")
    return {root+p for p in seen}

def transpose(x):
    return sum(((x >> (4*i+j)) & 1) << (4*j+i) for i,j in product(range(4), repeat=2))

def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            k = v.bit_length()-1
            if k in basis:
                v ^= basis[k]
            else:
                basis[k] = v
                break
    return len(basis)

def mul(x,y):
    return sum((sum(((x>>(4*i+k))&1)*((y>>(4*k+j))&1)
                    for k in range(4))%2)<<(4*i+j)
               for i,j in product(range(4),repeat=2))

def support(x):
    return [k for k in range(16) if x>>k&1]

def pure(a,b,c):
    return sum(1<<(256*i+16*j+k) for i in support(a) for j in support(b) for k in support(c))

def tensor(terms):
    return reduce(xor, (pure(*t) for t in terms), 0)

def pack(t):
    return sum(x<<(16*m) for m,x in enumerate(t))

def orbit(terms):
    for s,(a,b,c) in enumerate(terms):
        yield pack((a,b,0))<<(48*s)
        yield pack((a,0,c))<<(48*s)
    for g,k in product(range(3),range(16)):
        e = 1<<k
        vectors = []
        for a,b,c in terms:
            v = [(mul(e,a),0,mul(c,e)),(mul(a,e),mul(e,b),0),(0,mul(b,e),mul(e,c))][g]
            vectors.append(pack(v))
        yield sum(v<<(48*s) for s,v in enumerate(vectors))

def verify(path, checkout=None):
    check(sha(Path(path).read_bytes()) == ARCHIVE, "archive hash")
    rows = []
    target = sum(1<<(256*(4*i+j)+16*(4*j+k)+4*k+i) for i,j,k in product(range(4),repeat=3))
    with ZipFile(path) as z:
        names = z.namelist()
        check(len(names)==len(set(names))==784, "ZIP inventory")
        check(manifest(z,"repo/SHA256SUMS",783)==set(names)-{"repo/SHA256SUMS"}, "outer coverage")
        manifest(z,"repo/checkers/certcheck_zp/SHA256SUMS",3)
        for name,(stem,expected_rho,pin,digest) in TABLES.items():
            member = "repo/schemes/"+stem+".txt"
            data = z.read(member)
            terms = []
            for line in data.decode("ascii").splitlines():
                check(re.fullmatch(r"[0-9]+ [0-9]+ [0-9]+",line), "malformed factor row")
                terms.append(tuple(map(int,line.split())))
            check(len(terms)==47 and all(all(0<x<65536 for x in t) for t in terms), "term inventory")
            check(tensor(terms)==target, "tensor identity")
            check(all(len(set(t[m] for t in terms))==47 for m in range(3)), "duplicate factor")
            bad = terms.copy()
            bad[0] = (bad[0][0]^1,*bad[0][1:])
            check(tensor(bad)!=target, "negative control")
            rho = sum(rank([(x>>(4*i))&15 for i in range(4)]) for t in terms for x in t)
            jr = rank(pure(*(t[:m]+(1<<k,)+t[m+1:])) for t in terms for m in range(3) for k in range(16))
            orank = rank(orbit(terms))
            check((rho,jr,orank)==(expected_rho,2117,139), "rank mismatch")
            coeff = bytes((x>>k)&1 for a,b,c in terms for x in (a,b,transpose(c)) for k in range(16))
            check(sha(coeff)==digest, "ordered coefficient digest")
            lean_path = "lean/Brent/Paper2/Data/"+name+".lean"
            if checkout is not None:
                lean = (checkout/lean_path).read_bytes()
                check(blob(lean)==pin,"Lean blob mismatch")
                m = re.search(rb"def \w+Table : Array Int := #\[([\s\S]*?)\]",lean)
                check(m is not None,"missing Lean table")
                vals = [x.strip() for x in m[1].split(b",") if x.strip()]
                check(all(x in (b"0",b"1") for x in vals),"nonbinary Lean value")
                check(bytes(map(int,vals))==coeff,"literal Lean mismatch")
            rows.append({"name":name,"member":member,"member_sha256":sha(data),
                "lean_path":lean_path,"lean_blob":pin,"coefficient_sha256":digest,
                "terms":47,"coefficients":2256,"tensor_coordinates":4096,
                "rank_sum":rho,"jacobian_rank":jr,"orbit_rank":orank,
                "symmetry_kernel_dimension":142-orank,"negative_control_detected":True})
    check(len({r["rank_sum"] for r in rows})==5,"rank sums not distinct")
    return {"archive_sha256":ARCHIVE,"zip_members":784,
        "outer_manifest_entries":783,"inner_manifest_entries":3,
        "tables":rows,"total_coefficients":11280,"total_tensor_coordinates":20480,
        "output_factor_transposed":True,"checkout_literal_comparison":checkout is not None,
        "lean_kernel_receipt":False}

if __name__=="__main__":
    print(json.dumps(verify(sys.argv[1],Path(sys.argv[2]) if len(sys.argv)>2 else None),indent=2))
