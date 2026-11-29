# Unrestricted ambient reduction

Let W be the five-base normalized ordered 16-term core scheme, with two
unit scale anchors per term. Its marked point corresponds to the original
ordered DPS48 decomposition. The completed Brent local ring is isomorphic
to the completed local ring of W with 142 free formal variables adjoined.
This reduction does not require the nonlinear receiving surface or
rank-84 residual closure.

The six-base, 352-core-coordinate and 141-symmetry source is regular of
dimension 499. Its differential is injective. Choose formal ambient
coordinates (s,n) making the source n=0, with 1805 normal coordinates.
The exact 4096-coordinate tensor identity expresses the residual on the
source as the moving embedding of the 512 core residuals, for arbitrary
core tuples. Undo the symmetry action and project away from that
embedded tensor space using a projection L(s). Then L(s)F(s,0)=0,
so L(s)F(s,n)=D(s,n)n. The projected Jacobian has rank 1805 at the mark.
A unit 1805-square submatrix of D forces all normal coordinates into
the completed Brent ideal. On the source the remaining equations are
exactly the core equations, by the regular left inverse of the embedding.

The exact sixth-line differential identities integrate formally in
characteristic zero, by the coefficient recursion for the base and three
mode-matrix ODEs. Their coefficients have marked-unit denominators.
The resulting invertible transport takes arbitrary core decompositions
on the five-base slice to the moving six-base tensor. The marked etale
base change has determinant -2. Thus the sixth line and 141 symmetries
give 142 free formal coordinates, not merely independent tangent vectors.

The six-base core Jacobian has rank 348 on 358 coordinates. The ambient
Jacobian rank is 1805+348=2153, by restricting to the kernel of the
projected normal Jacobian, and the five-base core tangent dimension is
nine. Consequently local dimension 151 is equivalent to local dimension
nine at the normalized core mark.

## Exact replay

- Full source tensor identity: 4096 coordinates over the rational
  function field, with 96 incidence identities and 32 exterior terms.
- Sixth-line transport: 512 exact identities; common denominator -8
  at the mark.
- Source differential rank 499 and projected normal rank 1805, checked
  independently; the 16 paired core products are independent in each
  flattening.
- All 384 raw section factors and 512 normalized section coordinates
  match the five-base chart over its full function field.
- The two-parameter transfer surface has 256 exact input bindings and
  all 193 characteristic-zero Laurent identities (one determinant
  equality and 192 commutator entries). Its marked independent
  transfer minor is -1/8. Hence this subset of certificates alone
  proves the bounds 149 and 151, with no reliance on the nonlinear
  receiving-surface or residual-closure lemmas.
- The reciprocal graph has eight exact rank-four divisibilities, a
  geometrically integral generic fiber and a regular marked reciprocal
  chart with det(vY)=1. The exact common pivot equations were
  reconstructed at the diagonal and the mark. The marked eight-column
  differential minor is 42525/256, or 736 modulo 3943.

The separate archive DPS48_ambient_marked_reduction.zip has SHA-256

    4b7e89022fa2dfbfbae6cd9c0b390e02d9dfd9fea60e0e510a2b6e5fae5fbb50

It contains frozen input archives, exact verifiers, execution logs,
a proof of the formal reduction and a staged replay script. The
individual stages were executed; the newly packaged combined script
has not been executed as a whole. The archive is not embedded in
this checkout.

The remaining dimension-151 implication is wholly in the normalized
core. It requires the marked eight-dimensional compatible image and
the strict inclusion into the image of the actual relative pivot
component with all 84 residuals zero. No additional ambient integration
hypothesis is required. This note does not independently discharge the
generic nonlinear compatibility and relative spectral membership
chain, and the manuscript's equality statement is unchanged.
