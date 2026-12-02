# Agent 1 — first actual marked cross: audit and remaining certificate

Status: **OPEN.** No unconditional `actual_first_cross` theorem is supplied by this contribution. No Lean file was modified and no unverified proof was added.

Audited parent: `81751ee7c65f08c8536152367a52eb442339cc0a` on `lean/to-compile`. The GitHub comparison reported zero commits ahead or behind that baseline at inspection.

## Actual target and existing dependencies

```lean
theorem actual_first_cross :
    Commute Agent33MarkedDescentFinal.Z Agent72MarkedOdd.B
```

The direct path is `Brent/Paper2/Nonlinear/Agent140DirectCross.lean`:
* `remainder_exact`: the fixed-cofactor quadratic remainder equals the raw block numerator evaluated at the selected formal root.
* `remainder_binding`: the remainder equals the actual right-normalized defect multiplied on the left by the invertible original gauge and a nonzero scalar.
* `remainder_even_zero`: forbidden-parity entries vanish.
* `first_cross_of_remainders`: 28 selected entries suffice.
* `remainder_of_first_cross`: necessity of the entire remainder vanishing.
* `linear_factor_iff_remainder`: exact linear-factor certificate, not whole-cubic divisibility.

Supporting modules are `Agent133DirectMarkedRawColumns` (right cyclicity and physical binding), `Agent105MarkedDefectClosure` (trace moments), `Agent154DirectCrossReplay` (polynomial block products), `Agent156FinalCompression` (normalized coefficient support and exact polynomial moments), `Agent95MarkedDefect1`, and `Agent111FinalIntegration`. The source and root remain those of `Residual/ActualReceiverAffine.lean` and `Residual/RelativeReceivingRoot.lean`.

## Exact four-block calculation (mathematical derivation, not a new Lean declaration)

Use K = RelativeSourceSubstitution.K and beta = RelativeReceivingRoot.actualInput.b. Define E_i = Agent140DirectCross.A i + beta * Agent140DirectCross.D i, where scalar multiplication is understood on matrices. By affine_eval these are the original affine pencils evaluated at beta. E_0 and E_1 are even, E_2 odd. Write E_{i,gh} for the 4 by 4 block (g,h). Set

    V_g = E_{0,gg}
    U_g = E_{2,g,1-g}
    J_g = adj(E_{1,gg})

The diagonal blocks of the fixed cofactor J are J_0 and J_1; the other blocks are zero. The exact off-diagonal block of remainder is

    R_g = U_g J_{1-g} V_{1-g} - V_g J_g U_g.

This follows by block multiplication, or by applying the evaluation homomorphism to Agent154DirectCrossReplay.raw_upper_exact and raw_lower_exact and using Agent140DirectCross.remainder_exact. There is no full 8 by 8 adjugate or inverse in the certificate.

The remaining scalar identities are precisely the following 28 sufficient and necessary identities (zero-based global indices):

| rows i | columns j | count |
|---|---|---:|
| 0,1,2,3 | 4,5,6,7 | 16 |
| 4,5,6,7 | 1,2,3 | 12 |

In 4 by 4 coordinates: R_0(i,j)=0 for all i,j in Fin 4; R_1(i,j)=0 for all i in Fin 4 and j in {1,2,3}. The four entries of column 0 of the lower block are recovered by the existing trace/cyclicity lemma, not presumed zero. No additional actual off-diagonal scalar zero has been certified in this contribution.

For each pair the exact scalar to certify is

    remainder i j = c0 i j + beta * c1 i j + beta^2 * c2 i j = 0.

The synthetic quotient is already explicit:

    q_ij(X) = C(c1 i j) + C(c2 i j) * (X + C(beta)).

Thus the required polynomial equality is numerator i j = (X - C(beta))*q_ij(X). The certificate must use the actual K, A, D, J, and beta definitions; a free choice of coefficients or a new root is invalid.

### Why 28 is optimal using parity and cyclicity alone

This is a mathematical dimension argument, not a Lean-checked theorem in this report. Fix the actual odd cyclic right generator G. The space of even 8 by 8 matrices over K has dimension 32. A cyclic generator has centralizer K[G] of dimension 8, with basis 1,G,...,G^7. Indeed a commuting matrix is uniquely determined by its action on the cyclic row; the first eight powers are independent by the Krylov unit. The powers alternate parity and the even and odd matrix spaces meet only in zero, so the even part of the centralizer has dimension 4, with basis 1,G^2,G^4,G^6. Therefore T -> G*T-T*G on the even matrix space has rank 28. Multiplication by the invertible even gauge and nonzero weight in remainder_binding preserves this dimension. The existing trace argument makes the 28 chosen coordinate functionals injective on that image. Fewer scalar linear coordinate tests cannot suffice uniformly on this space using only parity and cyclicity. Further actual source-specific identities could reduce the count, but none were established here.

## Recent exact progress and alternative path

* `54646a3d5e5b3ffb910eb43c955f477f4da17959`: Agent137GraphCertificateClosure introduces actual_graph_left_zero, actual_graph_right_zero, actual_symmetryNumerator_zero and actual_graph_common_zeros using exact chord interpolation.
* `81751ee7c65f08c8536152367a52eb442339cc0a`: adds actual_graph_vector_zero (packed constants). These are actual graph-plane coefficient zeros, not the marked cross at the independent ruling parameter.
* `db6922b8c52d`: Agent93CubicObstructionFinal supplies actual_cubic_ruling_closure; this is an odd-ruling result, not first cross.
* Agent131WeightedRankClosure.first_axis_of_graph_constants_and_moving_identities consumes the now-available graph constants but also requires hDegree, hDiagC, hDiagRaw, and hArchive. I did not find an unconditional discharge of all four in the reviewed modules. Agent155DerivativeRepair removes same-grade obligations, not the surviving off-grade moving identities.

A direct characteristic-zero certificate avoids those derivative obligations. The external upstream replay reports 32 linearized cross identities over the full rational function field, but the original coefficient ZIP and publication bundle are not embedded in the checkout (see certificates/dps48/upstream-audit.md). Agent153FourScalarReplay is at a fixed six-base anchor and treats the second cross; it is not a proof of the first actual formal cross. No external receipt is treated as a Lean theorem.

## Compilation and changes

* Lean toolchain required by checkout: leanprover/lean4:v4.29.1.
* Mathlib revision: 5e932f97dd25535344f80f9dd8da3aab83df0fe6.
* The execution environment had neither lean nor lake on PATH; direct clone failed because github.com could not be resolved. The connector could read the repository. The baseline had no combined status checks or branch workflow runs in the queried GitHub API.
* No Lean compilation or axiom audit was performed. The target has not been kernel-checked or proved by this contribution.
* Changed file: only this audit report. No edits to another agent's modules, source coefficients, receiving reference, root selection, or existing Git history.
* Commit SHA: the commit that introduces this report (reported separately by GitHub).

Next required work: establish the 28 actual characteristic-zero evaluations (or a source-specific exact reduction with proof), then apply first_cross_of_remainders, compile the new module, and inspect `#print axioms actual_first_cross`. No assumption about whole-cubic divisibility follows from evaluation at the selected root.
