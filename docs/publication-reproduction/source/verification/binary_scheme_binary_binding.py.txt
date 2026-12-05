#!/usr/bin/env python3
"""BINARY_SCHEME independent binary input and certificate replay (not Lean verification)."""
from collections import Counter
from pathlib import Path
import hashlib
import itertools
import json
import re
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
NAMES = {"AT47":"AT47","KM47":"KM47","C3":"C3","C4":"C4","C5":"C5","Gamma47-B":"Gamma47B"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def git_blob(path):
    b = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
    return len(pivots)

def matrix_rank(a):
    return rank(sum(int(v) << j for j,v in enumerate(row)) for row in a)

def cyclic(a):
    a = a.reshape(47,3,4,4).copy()
    a[:,2] = a[:,2].swapaxes(-1,-2)
    return a

def check(name, a, support):
    require(a.shape == (47,3,16) and np.isin(a,[0,1]).all(), name+" input")
    path = ROOT/"lean/Brent/Paper2/Data"/(NAMES[name]+".lean")
    text = path.read_text()
    match = re.search(r"#\[(.*?)\]", text, re.S)
    require(match is not None, name+" table literal")
    lean = [int(x) for x in re.findall(r"-?\d+", match.group(1))]
    require(lean == a.reshape(-1).tolist(), name+" Lean table mismatch")
    require(support == sorted(set(support)) and all(0<=e<4096 for e in support), name+" support")
    support = set(support)
    rows, aug = [], []
    witness_row, witness_rhs = 0, 0
    for i,j,k in itertools.product(range(16), repeat=3):
        e = 256*i+16*j+k
        discrepancy = -int(i%4==j//4 and k==4*(i//4)+j%4)
        row = 0
        for s,(u,v,w) in enumerate(a.tolist()):
            x,y,z = u[i],v[j],w[k]
            discrepancy += x*y*z
            row |= ((y*z<<i)|(x*z<<(16+j))|(x*y<<(32+k))) << (48*s)
        require(discrepancy%2==0, name+" tensor")
        half = (discrepancy//2)&1
        rows.append(row)
        aug.append(row|(half<<2256))
        if e in support:
            witness_row ^= row
            witness_rhs ^= half
    jr, ar = rank(rows), rank(aug)
    require((jr,ar)==(2117,2118), name+" ranks")
    require(witness_row==0 and witness_rhs==1, name+" cokernel witness")
    fp = Counter(tuple(sorted(matrix_rank(m) for m in t)) for t in cyclic(a))
    return {"lean_blob":git_blob(path), "entries":len(lean), "jacobian_rank":jr,
            "augmented_rank":ar, "witness_weight":len(support),
            "fingerprint":{"".join(map(str,k)):v for k,v in sorted(fp.items())}}

def main():
    inputs = ROOT/"verification/inputs.npz"
    witnesses = json.loads((ROOT/"verification/hensel-witnesses.json").read_text())
    cert = json.loads((ROOT/"verification/gamma-equivalence.json").read_text())
    report = {"inputs_git_blob":git_blob(inputs), "tables":{}}
    with np.load(inputs,allow_pickle=False) as d:
        for name in NAMES:
            report["tables"][name] = check(name,d[name],witnesses[name]["witness_support"])
        fingerprints = [report["tables"][n]["fingerprint"] for n in NAMES if n!="Gamma47-B"]
        require(len({json.dumps(f,sort_keys=True) for f in fingerprints})==5,"fingerprints not distinct")
        require(report["tables"]["Gamma47-B"]["fingerprint"]==report["tables"]["C5"]["fingerprint"],"Gamma fingerprint")
        require(cert["source"]=="Gamma47-B" and cert["target"]=="C5" and cert["mode_order"]==[2,0,1]
                and cert["transpose_all"] is False,"Gamma certificate convention")
        g = np.array(cert["vertex_matrices"],dtype=np.int64)
        perm = cert["term_permutation"]
        require(sorted(perm)==list(range(47)) and all(matrix_rank(m)==4 for m in g),"Gamma units/permutation")
        a,b=cyclic(d["Gamma47-B"]),cyclic(d["C5"])
        for s,m in itertools.product(range(47),range(3)):
            require(np.array_equal((g[m]@a[s,(m+2)%3])%2,(b[perm[s],m]@g[(m+1)%3])%2),"Gamma factor")
    report["gamma"]={"matched_terms":47,"coordinates":2256}
    print(json.dumps(report,sort_keys=True,indent=2))

if __name__=="__main__":
    main()
