import Brent.Paper2.Nonlinear.GraphSecantDeterminant

/-! Two further original chord denominators follow from the original
six-sample rank certificate over any field. These implications may be
applied to a separately verified residue determinant before constructing
the regular generic samples. They do not assume the generic rank while
constructing its regularity proof, and they do not assert that the final
chord denominator is forced by rank.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open AffineQuadraticEvaluationDeterminant

variable {F : Type*} [Field F]

/-- The second original chord has nonzero leading coefficient. If its
totalized parameter were zero, the explicit second-parameter factor
would make the original evaluation determinant zero. -/
theorem second_chord_leading_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    chordA z h d p1 (p4 z h d)≠0 := by
  intro ha
  apply hr
  rw [sampleMatrix_det_chord_factors]
  simp only [chordChainFactor,ha,div_zero,mul_zero,zero_mul]

/-- A zero leading coefficient for the third original chord returns
p2 again at p6, repeating rows zero and four of the same sample matrix. -/
theorem third_chord_leading_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    chordA z h d (p2 z) (p5 z h d)≠0 := by
  intro ha
  apply hr
  have hp : samples z h d (0 : Fin 6)=samples z h d 4 := by
    change p2 z=p6 z h d
    simp only [p6,third,ha,div_zero,zero_mul,add_zero]
  apply Matrix.det_zero_of_row_eq (show (0 : Fin 6)≠4 by decide)
  funext k
  simp only [sampleMatrix,hp]

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
