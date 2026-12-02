# Separate arithmetic check of the DPS48 residual closure

## Input and invocation

Use the original archive `DPS48_actual_anchor_relative_closure.zip` from
the full-chain publication package. Its SHA-256 is
`671eda94983d5fb0743337c570ed269f556c6c65cd2f5888e1a7457b548f8764`.
Extract it into a fresh directory. From the Git checkout run:

    python3 certificates/dps48/independent_residual_rebuild.py /path/to/extracted/archive
    python3 certificates/dps48/independent_residual_minor.py /path/to/extracted/archive

The directory argument is the directory containing `spectral/`. The
scripts require NumPy and the Python standard library. They import none of
the original certificate-generation or rank routines.

## Scope and result

The first script reconstructs the marked coefficient matrix from
`small_sources.json` (source index 2, ruling parameter 1),
`moving_exact_input.txt`, the rational reflection and upper-frame
coefficients, and the 84 original omission indices. It reconstructs the
nine sets of normalized reference ratios, the two transfer equations,
their 64-by-64 spectral Jacobians, and the 64-by-84 error coefficient
blocks. All rational inputs are reduced with an explicit denominator
inverse modulo 3943. Gauss--Jordan elimination obtains the selected
46-column pivots and the marked ideal-membership coefficient matrices.
The reconstructed nine residual blocks are compared entry by entry with
`rank_stack.npz`. The second script independently checks the fixed 84
rows and all 84 columns, using fraction-free Bareiss elimination over
the integers on the stored residue representatives (not the original
modular rank routine). A duplicate-row negative control must give zero.

Executed on November 30, 2026, using the original archive with the hash
above. The exact output of the combined check was:

```json
{
  "input_sha256": "8714d0fece423e4742095a1d015f8917c97e3287e6d84ded91529aaa62a9b97f",
  "matrix_shape": [576, 84],
  "minor_order": 84,
  "prime": 3943,
  "det_mod_p": 1785,
  "duplicate_row_control": "pass",
  "scope": "marked coefficient reconstruction and minor only; not full-field symbolic compatibility or external peer review",
  "groups": 9,
  "coefficient_entries_rebuilt": 48384,
  "entrywise_match": true
}
```

This is an independent implementation of the arithmetic **at the
rational mark**. It is not independent verification by an external
researcher. It reuses the archived rational reference matrices,
normal velocities and omission indices; it does not independently
regenerate those inputs from the original Brent tensor.

In particular it does **not** establish the full-field compatibility
of the receiving map, the existence and regularity of the divided
references, the relative spectral ideal membership, or the physical
identification of the source. Those are hypotheses established in
the symbolic and geometric certificate chain as described in Section 6.
Only after the exact identity Q_res e = 0 has been derived in the
completed physical local ring does the nonzero marked minor certify a
unit, forcing e = 0 in all orders. The new check addresses the numerical
part of that implication, not the whole theorem.

The original twenty-stage receipt is unchanged. No new full-chain
replay, Lean compilation or external peer review is claimed in this
editorial revision.
