# Receiving-pencil division and first-jet verification

The nonlinear receiving-family argument now has an additional exact replay of its donor-pencil division identities and odd-diagonal first-jet identities. This is a verification checkpoint, not a change to the unconditional theorem statements in the manuscript.

- All 32 independent donor-pencil division entries vanish over the integers after denominator clearing. The other block follows by parity. A deterministic mixed-radix integer evaluation uses explicit degree and coefficient L1 bounds; the digit base exceeds twice the coefficient bound. A perturbed input produces five nonzero donor-monomial slots.
- The division weights and denominator factors were regenerated and agree byte for byte. The four odd-diagonal first-jet identities vanish exactly; the negative perturbation produces 66 nonzero terms. Ninety-four coefficient-input files were matched against the original source archive.
- The nine relative reference groups pass the exact rational checks. The residual 84-square minor has residues 1785, 5839, 45409 and 13532 modulo 3943, 18307, 65521 and 65519, respectively. These are nonvanishing certificates, not modular zero tests.
- The two-root interpolation and root-free receiving map have identical scalar, even and tracefree odd coefficients, as verified by symbolic identities with arbitrary mixing-map entries. In particular the same scalar denominator is used in both odd slices.

The separately prepared `DPS48_donor_division_and_odd_jet_certificate.zip` contains the new verifier, frozen inputs, logs and replay script. SHA-256:

`ec33b87e124c5e0805f35ed65888768504677b1e85a6b835cf7911c2e319a1a2`

The archive is not embedded in this checkout. Its checks were executed in stages; the consolidated replay is provided for independent verification. The exact compatibility identities must be used with the existing geometric image-closure and local ideal-membership arguments; neither these tests nor the residual rank alone imply local dimension 151. No counterexample has been found. The complete historical dependency chain has not been independently audited end to end, so the manuscript's unconditional conclusions are unchanged.
