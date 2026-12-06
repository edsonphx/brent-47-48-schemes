# RESTRICTED_TANGENTS: rational open-locus proof plan and quartet persistence

OpenQuartets proves the open-locus stationary-quartet injectivity candidate
at each original rational mark. For a fixed mark the 72 certified
quartets give 72 full-column-rank augmented polynomial matrices. At the
mark, injectivity follows from the modular transfer. Select one nonzero
maximal minor per matrix by the rank/minor theorem and multiply their
determinants as polynomials. This product is nonzero at the mark. No
new determinant evaluation is needed.

The mathematical remaining composition is as follows.

1. On each mark's principal open, exclude zeros of the 96 gauge-factor
   numerators and the LWH denominator. Each is nonzero at that mark.
2. The four actual chart velocities are rational functions of the curve
   parameter. Their normalized four-by-four pivot determinant is a
   rational function, nonzero at the mark by RationalMinimum.
   Clear its denominators, all nonzero there, and exclude the numerator
   zero set. The stationary-span argument then applies pointwise.
3. The full 147-row minor of the actual orbit, curve, four chart
   velocities and external witness is also rational in the parameter.
   Its numerator is nonzero at the mark by the existing marked
   certificate. The same orbit-rank upper bound of 141 applies
   universally, and the core tangent lies in the stationary span.
   Thus the external witness is outside O + K_C + <D'>.
4. The external witness remains supported on at most 16 terms by the
   existing coefficient-level support_subset lemma and remains tangent
   by tangent_all. The lower bound forces support exactly 16 on the open.
5. The union of the two resulting principal opens is a nonempty
   Zariski-open set containing both marks. Over Q it is the principal
   open for P0^2 + P1^2, not P0*P1: the latter would unnecessarily require
   both choices of gauge and minors to be valid at both marks.

The Lean source here formalizes the first-stage polynomial-minor
persistence, not the entire rational-function denominator argument
in steps 1--5. Kernel acceptance is pending, as required by the
no-compilation/no-CI constraint.
