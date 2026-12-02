#!/usr/bin/env python3
"""Independent check of the stored residual matrix, NOT of its symbolic origin.
Usage: python independent_residual_minor.py /path/to/extracted/actual_anchor_archive
Requires NumPy only to read NPZ; all determinant arithmetic uses Python integers.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

P = 3943
ROWS = (92,93,94,95,114,115,116,117,118,119,156,157,158,159,178,179,
        180,181,182,183,220,221,222,223,242,243,244,245,246,247,284,285,
        286,287,306,307,308,309,310,311,348,349,350,351,370,371,372,373,
        374,375,412,413,414,415,434,435,56,57,58,59,60,61,62,63,28,29,
        436,437,438,439,476,477,478,479,498,499,500,501,502,503,540,541,542,543)
NAMES = ('EE','M-moving-0','M-moving-1','H','reflected','mode1-0-0--1',
         'mode1-0-1--1','mode2-0-0--1','mode2-0-1--1')

def bareiss(a):
    """Fraction-free determinant over Z, with exact divisions and row swaps."""
    a = [list(map(int, row)) for row in a]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n-1):
        i = next((i for i in range(k,n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k],a[i] = a[i],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r = divmod(pivot*a[i][j]-a[i][k]*a[k][j],previous)
                if r:
                    raise ArithmeticError('non-exact Bareiss division')
                a[i][j] = q
            a[i][k] = 0
        previous = pivot
    return sign*a[-1][-1]

def check(root):
    path = root/'spectral'/'reference_groups'/'rank_stack.npz'
    with np.load(path, allow_pickle=False) as archive:
        q = archive['Q']
        assert q.shape == (576,84) and q.dtype.kind in 'iu'
        assert tuple(archive['rows'].tolist()) == ROWS
        assert tuple(archive['columns'].tolist()) == tuple(range(84))
        assert tuple(archive['names'].tolist()) == NAMES
        assert np.all((q >= 0) & (q < P))
        a = q[list(ROWS),:].tolist()
    d = bareiss(a)
    assert d % P == 1785, 'residual minor mismatch'
    # Negative control: duplicate a selected row; the determinant must vanish.
    a[-1] = a[0][:]
    assert bareiss(a) == 0
    return {'input_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'matrix_shape': [576,84], 'minor_order': 84, 'prime': P,
            'det_mod_p': d % P, 'duplicate_row_control': 'pass',
            'scope': 'stored matrix minor only; no symbolic binding or external peer review'}

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    print(json.dumps(check(parser.parse_args().root), indent=2))
