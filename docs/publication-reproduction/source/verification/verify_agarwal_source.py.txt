#!/usr/bin/env python3
"""Authenticate Agarwal's source and regenerate the twelve-term replacement.
Standard library only; no archived code, Lean, or CI is executed.
"""
import hashlib
import io
import json
import struct
import sys
import zipfile
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

OUTER = 'e3663c16a2fd2b17bd9df9eab295e63330b75c90ea8fab9bca4584bbac915e88'
DEPENDENCY = 'f06217a4382e15e79c5f16f3f0dc21c4ac2c10a3cf905d8417fd7e631b20cebb'
REVIEW = 'f85a3d840f6c97c798ca5f63d601150ab15f11b02627ac3b981ec043fb4083c4'
FAMILY = '535421192a0935ea16a0daa0f65844cd45d25eb41644503b5f0890566e3318ef'
REPLACEMENT = 'c6a4a4546f3256b9c590c770403df551c52dfb2850b8dbdad76d176e32c01c36'
TABLE_DIGESTS = ('b1e644bf69d1eb67d6e7a6b40cb8a2439196258991b5399aa395b6377ca435a4',
                 '2059e00738e93f043679e5b0be8a12cb61c09c07648d023c92309b953b31fcac')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def manifest(z, prefix, expected):
    names = z.namelist()
    require(len(names) == len(set(names)), 'duplicate zip member')
    lines = z.read(prefix + 'SHA256SUMS').decode().splitlines()
    seen = set()
    for line in lines:
        h, name = line.split(None, 1)
        name = name.strip().removeprefix('*').removeprefix('./')
        require(name not in seen and sha(z.read(prefix + name)) == h, name)
        seen.add(name)
    require(len(seen) == expected, 'manifest count')
    return len(seen)


def load(blob, key):
    data = blob.read(key)
    return data


def combine(basis, c):
    return [sum((v[i] * a for v, a in zip(basis, c)), Q(0))
            for i in range(len(basis[0]))]


def coordinates(basis, x):
    n = len(basis)
    a = [list(row) + [v] for row, v in zip(zip(*basis), x)]
    for j in range(n):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        require(pivot is not None, 'dependent chart basis')
        a[j], a[pivot] = a[pivot], a[j]
        d = a[j][j]
        a[j] = [v / d for v in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                d = a[i][j]
                a[i] = [v - d*w for v, w in zip(a[i], a[j])]
    require(all(not any(r) for r in a[n:]), 'outside chart span')
    c = [a[j][-1] for j in range(n)]
    require(combine(basis, c) == x, 'chart reconstruction')
    return c


def tensor(t):
    return tuple(a*b*c for a, b, c in product(*t))


def total(ts):
    return tuple(map(sum, zip(*(tensor(t) for t in ts))))


def unit(i, n):
    return [Q(j == i) for j in range(n)]


def columns(rows, d):
    return [[Q(v, d) for v in col] for col in zip(*rows)]


def integer_table(terms, scales):
    require(len(terms) == 48, 'wrong term count')
    result = [t[m][4*(i % 4) + i//4 if m == 2 else i] * scales[m]
              for t in terms for m in range(3) for i in range(16)]
    require(all(x.denominator == 1 for x in result), 'nonintegral encoding')
    a = list(map(int, result))
    target = scales[0]*scales[1]*scales[2]
    for i, j, k in product(range(16), repeat=3):
        value = sum(a[48*s+i]*a[48*s+16+j]*a[48*s+32+k] for s in range(48))
        require(value == target * int(i % 4 == j//4 and i//4 == k//4 and j % 4 == k % 4),
                'Brent tensor mismatch')
    return sha(struct.pack('<2304q', *a))


def main(path):
    data = Path(path).read_bytes()
    require(sha(data) == OUTER, 'publisher archive hash')
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        root = 'rigidity-jsc-revised-evidence/'
        outer_count = manifest(z, root, 78)
        dep = load(z, root + 'dependencies/jsc_public_proof_dependency.zip')
    require(sha(dep) == DEPENDENCY, 'public dependency hash')
    with zipfile.ZipFile(io.BytesIO(dep)) as z:
        root = 'jsc_final_supplementary_evidence/'
        inner_count = manifest(z, root, 407)
        review = load(z, root + 'dependencies/previous_review/submission_review_20260908.zip')
        family_copy = load(z, root + 'current_source/rigidity_tree/artifact/data/family_t2.json')
    require(sha(review) == REVIEW, 'review dependency hash')
    with zipfile.ZipFile(io.BytesIO(review)) as z:
        root = 'submission_review_20260908/evidence/'
        original = load(z, root + 'strong12_obstruction/family_t2.json')
        require(original == family_copy == load(z, root + 'rank12/rigidity12_certificate/family_t2.json'), 'family copies differ')
        exported = load(z, root + 'strong12_obstruction/alternative_raw16.json')
    require(sha(original) == FAMILY and sha(exported) == REPLACEMENT, 'member hash mismatch')
    terms = [[[Q(*v) for v in f] for f in t] for t in json.loads(original)]
    require(len(terms) == 48 and all(len(t) == 3 and all(len(f) == 16 for f in t) for t in terms), 'family shape')
    F, G, U = [9,25,28,35], [12,19,22,32], [4,17,34,40]
    support = sorted(F+G+U)
    bases = [[terms[i-1][m] for i in ids] for m, ids in enumerate([F+G,F+G,G+U])]
    c = {i: [coordinates(bases[m], terms[i-1][m]) for m in range(3)] for i in support}
    R = columns([[12,12,12,-3],[12,-12,12,3],[12,12,-12,3],[-12,12,12,3]],8)
    A = columns([[9,-3,-3,1],[-3,9,1,-3],[-3,1,9,-3],[1,-3,-3,9]],8)
    B = columns([[3,0,0,1],[0,3,-1,0],[0,-1,3,0],[1,0,0,3]],2)
    C = [[v/2 for v in col] for col in B]
    zero = [Q(0)]*4
    bottom = [[unit(j,4)]*3 for j in range(4)]
    bottom += [[c[i][0][4:],c[i][1][4:],R[j]] for j,i in enumerate(U)]
    require(total(bottom) == total(list(zip(A,B,C))), 'bottom tensor identity')
    chart = []
    for f, (j, lam) in enumerate(zip([2,0,3,1], [Q(3),Q(-3),Q(-3,4),Q(-3)])):
        cf = c[F[f]][2][:4]
        require(c[F[f]][2][4:] == zero and R[j] == [lam*v for v in cf], 'line relation')
        chart.append([unit(f,8), [x+lam*y for x,y in zip(unit(f,8), zero+c[U[j]][1][4:])], cf+zero])
    chart += [[zero+a,zero+b,c0+zero] for a,b,c0 in zip(A,B,C)]
    chart += [[c[i][0],c[i][1],[-v for v in R[j]]+unit(j,4)] for j,i in enumerate(U)]
    require(total([c[i] for i in support]) == total(chart), 'chart tensor identity')
    alternate = [[combine(bases[m], t[m]) for m in range(3)] for t in chart]
    require(total(alternate) == total([terms[i-1] for i in support]), 'ambient replacement identity')
    new = [tensor(t) for t in alternate]
    require(len(set(new)) == 12 and all(any(t) for t in new) and set(new).isdisjoint(map(tensor, terms)), 'replacement degeneracy')
    payload = {'source_sha256':FAMILY, 'support_1indexed':support,
               'alternative_factors':[[[[v.numerator,v.denominator] for v in f] for f in t] for t in alternate]}
    regenerated = (json.dumps(payload, sort_keys=True, separators=(',',':'))+'\n').encode()
    require(regenerated == exported, 'regenerated export differs byte-for-byte')
    complete = [t for i,t in enumerate(terms,1) if i not in support] + alternate
    digests = [integer_table(terms,[1,8,16]),integer_table(complete,[4,8,32])]
    require(tuple(digests) == TABLE_DIGESTS, 'canonical Lean table digest mismatch')
    print(json.dumps({'publisher_sha256':OUTER,'dependency_sha256':DEPENDENCY,
      'review_sha256':REVIEW,'outer_manifest_entries':outer_count,'inner_manifest_entries':inner_count,
      'family_sha256':FAMILY,'replacement_sha256':sha(regenerated),'support_1indexed':support,
      'source_terms':48,'replacement_terms_regenerated':12,'replacement_coefficients':576,
      'bottom_tensor_coordinates':64,'chart_tensor_coordinates':512,'ambient_replacement_coordinates':4096,
      'table_coefficients':4608,'full_table_tensor_coordinates':8192,'table_sha256_i64le':digests,
      'byte_identical_export':True,'lean_kernel_receipt':False}, indent=2))


if __name__ == '__main__':
    main(sys.argv[1])
