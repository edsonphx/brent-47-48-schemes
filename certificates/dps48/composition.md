# Composition of the all-orders local-dimension argument

## Scope

This mathematical note records the current exact dependencies of the DPS48
dimension-151 construction. The complete integrated proof is still under
review. The manuscript's unconditional claims are unchanged.

## Boundary identification

Over the generic graph field, write \(B=QY_e^{-1}\), let \(h=\operatorname{tr}B\),
\(d=\det B\), and let \(B_o\) be the odd block in its unscaled frame.
The checked graph identities give
\[
\operatorname{tr}B_o=h/(z+1)^2,\qquad
\det B_o=d/(z+1)^2.
\]
For \(J=\left(\begin{smallmatrix}0&-A\\1&0\end{smallmatrix}\right)\),
the tracefree plane \(c_g a+m+Ab=0\) maps under left multiplication
by \(J\) onto \(\operatorname{span}(I,B)\). The nonzero off-diagonal
entry of \(B\) certifies the plane identification. These identities hold
over the function field, not only at a rational anchor.

Put
\[
D_v=4d(z+1)^2-h^2z(z+2),\quad
\alpha_v=-2d(z+1)(z+2)/D_v,\quad \beta_v=hz(z+2)/D_v,
\]
\[
N(\alpha,\beta)=(1+\alpha+h\beta)I-(z+1)\beta B_o,\qquad
\ell(\alpha,\beta)=1+2\alpha+zh\beta/(z+1).
\]
Let \(V_e=(1+\alpha_v)I+\beta_vB\),
\(N_v=N(\alpha_v,\beta_v)\), \(\ell_v=\ell(\alpha_v,\beta_v)\),
and \(V_o=\operatorname{adj}(N_v)/\ell_v\).

For a tracefree even displacement \(A_e\), write
\(V_e J A_e=\delta_\alpha I+\delta_\beta B\).
Then with
\[
\delta_N=(\delta_\alpha+h\delta_\beta)I-(z+1)\delta_\beta B_o,
\qquad
L=(2\delta_\alpha+zh\delta_\beta/(z+1))/\ell_v,
\]
the odd displacement is characterized by
\[
J A_o+L I=N_v\operatorname{adj}(\delta_N)/\det N_v .
\]
The two basis rows of the plane were checked by denominator-cleared
integer polynomial identities. The ten stored boundary fractions
(two normalizations and eight correction entries) agree generically,
with a deliberately perturbed coefficient rejected in each row.
The four-slot correction vanishes on this plane. Its off-boundary
nonlinear identities require their separate certificate.

At the diagonal, \(u=0,a=0,b=1/A\) yields \(A_e=J/A\),
\(V_e J A_e=-V_e\), \(\delta_\alpha=-1-\alpha_v\),
\(\delta_\beta=-\beta_v\), \(\delta_N=-N_v\), and
\(1+L=-1/\ell_v\). Thus \(A_o=-(1+L)J^{-1}\).
This identifies the actual diagonal in both grades using the reflected
reference identity. It does not require specializing a singular generic
gauge at the marked coordinate.

## Composition lemma and exact hypotheses

The following implication is independent of the choice of coordinates.

* Let the six-parameter marked base be regular. Suppose the compatible
  receiving family over its function field is a geometrically integral
  surface, with a primitive cubic boundary and a regular specialization
  to the actual diagonal. Suppose the same pivot equations have unit
  recovery determinants at the diagonal and the marked zero point.
  The compatible image closure then contains the diagonal: primitivity
  over the DVR at the boundary parameter makes the hypersurface
  torsion-free over that DVR. A two-dimensional closure inside the regular
  two-dimensional pivot germ equals that germ. The zero section lies in
  the same closure provided the graph curve connecting the two sections
  is in that chart. The regular zero section over the base is contained
  in the closure since its polynomial equations vanish in the base's
  fraction field. With a regular eight-dimensional pivot germ at the
  mark, the image closure of dimension eight has zero defining ideal
  there.

* Suppose the fixed-total relative construction dominates the absolute
  compatible source. Its nine independent derivatives in the actual
  ten-dimensional regular pivot ring, together with a nonzero
  receiver-rank normal derivative, imply that its image is dense in the
  regular rank-four divisor \(h=0\). The omitted residuals satisfy
  \(g=h e\). This does not identify two unrelated off-shell pivot rings.

* In the completed relative ring, a smooth nine-dimensional source
  with invertible differential onto that divisor identifies their
  completed local rings at the rational anchor. Hence its graph
  coordinates lift from the divisor. With the five moduli fixed, the
  graph equation solves for the other graph coordinate by its unit
  partial derivative. Choosing lifts whose normal derivatives differ
  by one gives the two moving references. Their four vanishing receiver
  slices are divisible by \(h\), and the four alternate-mode references
  admit the corresponding division of columns. The divided reference
  matrices must be units, and their ratios must coincide with ratios
  of the actual commuting pencils over the fraction field. The
  common-total compensation is
  \[
  W_\beta(\gamma)=[I,(I-P_\gamma P_\beta^{-1})L_\beta].
  \]
  It annihilates the compatible receiver and gives prescribed target
  \(H-E_\gamma\). With the relative spectral ideal membership lemma,
  the universal block equations give regular relations \(Qe=0\).
  The checked nonzero 84-square minor forces \(e=0\).
  Faithful flatness descends this equality from completion.

* Localizing at the generic point of \(h=0\) gives a DVR. Its equal
  characteristic zero completion admits a coefficient field over the
  reference function field: lift a separating transcendence basis
  and then a primitive algebraic element by Hensel's lemma.
  Taking \(h=t\) yields a rank-increasing formal arc of the fixed-total
  compatible pair.

* Suppose the corrected eight marked core directions and 142 integrated
  ambient directions give a rank-150 formal family of ordered Brent
  solutions, on which the specified receiver first-mode rank is at
  most four. The map to the 150-variable power series ring is surjective
  after completion. Its affine prime kernel defines an irreducible
  closure \(B\) of dimension at least 150 through the original mark.
  The dominant relative source and this formal family have a common
  extension of their generic core fields. In that extension the
  transverse arc is centered at the same ordered core data. Simple
  eigenvalues and rank-one spectral projectors lift; unit term
  rescalings and ordering match the original factors. The eight paired
  rank-one products must be independent. Undo the common ambient
  gauges and hold the 32 exterior terms fixed, using the exact
  original tensor identity. This gives an ordered Brent arc whose
  kernel is strictly contained in the prime of \(B\), witnessed by a
  receiver minor of order five.

The strict prime containment gives local dimension at least 151, and
the exact Jacobian upper bound gives at most 151. This implication
requires the same source and ring in every hypothesis. It is not a
claim that the hypotheses are discharged solely by the nonzero minors.

## Exact evidence and provenance

The separate audit increments record the following additional tests:
three donor determinants over characteristic zero; 32 nonlinear
correction identities; 193 Laurent identities; 64 linearized
correction identities (32 independent entries); ten boundary fractions;
four traces and 16 correction slot identities; 32 cofactor divisions;
128 resolvent products; 64 regenerated resolvent coefficients; two
determinant remainder coefficients; 399 rank-input coefficients;
48,384 entries of the residual matrix. The latter matrix has a minor
1785 modulo 3943. The marked internal differential has determinant
1/4. These are individual certificate results, not a substitute for
the proof of the composition lemma's hypotheses.

The following four separately archived audit supplements were recovered
and checked for ZIP integrity and all internal manifest entries
(181 files in total). They are not embedded in the current checkout.

| Supplement | SHA-256 |
|---|---|
| DPS48_boundary_transfer_certificate.zip | b789c45a7713e5f0f1a74abbe71df946fca5a34f02183b7e95a719e303ebb3d6 |
| DPS48_four_slot_provenance_audit.zip | 3291e51e191407a074c78f1258c9ceca58ae75a3d5dd1845b3d9ce725bd234d8 |
| DPS48_reference_binding_audit.zip | e0b76a13a21b6f28e5973fc7262b5b04b21e3942496538f437db9708484fb887 |
| DPS48_residual_closure_audit.zip | a10b2249409ca41237fc181078aafb46620928aee2d4492ec8c391a27da202f9 |

Nine cross-archive/input comparisons matched byte for byte: the moving
reference data, reflection, graph, weighted skew table, adjugate input
and each of the four correction files. Hash agreement certifies
provenance only, not an algebraic identity.

## Remaining obligation

The full nonlinear receiving construction must be tied to the same
marked ordered family used in the integrated rank-150 map, and the
relative divided residual identities must be verified for that very
source. The geometric implication above specifies what must be
established. Neither a new finite-jet experiment nor another modular
rank test can substitute for this composition. No counterexample
to 151 is asserted, and no unconditional theorem is announced here.
