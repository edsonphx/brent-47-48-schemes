import Brent.Paper2.Nonlinear.GraphSecantRankCenter
import Brent.Paper2.Nonlinear.GraphSecantRankDenominators

/-! The original sample rank supplies the two graph denominators at
the central sample. The first is a factor of the original chord from
the fixed seed. The second is its nonzero multiple at the same original
gauge center. No additional physical openness or residue test is needed. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate

variable {F : Type*} [Field F]

/-- The graph denominator is the quadratic factor in the original
chord from the fixed seed `p1`. -/
theorem chordA_p1_factor (z h d : F) (q : F × F) :
    chordA z h d p1 q = graphD h d q.1 q.2 *
      (2*(z+1)*(q.1+1)+z*h*q.2) := by
  dsimp only [chordA,p1,graphD,graphE]
  ring

/-- The second original chord denominator already forces the graph
denominator at the central original sample to be nonzero. -/
theorem central_graphD_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    graphD h d (p4 z h d).1 (p4 z h d).2≠0 := by
  intro hD
  apply second_chord_leading_ne_of_sample_det_ne_zero z h d hr
  rw [chordA_p1_factor,hD,zero_mul]

/-- At the original gauge center, the second graph denominator is
exactly `-(z+1)` times the first. -/
theorem center_graphDt_eq (z h d : F) (hd : centerDen z h d≠0) :
    graphDt z h d (center z h d).1 (center z h d).2 =
      -(z+1)*graphD h d (center z h d).1 (center z h d).2 := by
  simp only [center,graphDt,graphD,graphE]
  field_simp [hd] <;> simp only [centerDen] <;> ring

/-- The same original sample rank forces the second denominator,
because it also supplies `z+1≠0` and the original center identity. -/
theorem central_graphDt_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    graphDt z h d (p4 z h d).1 (p4 z h d).2≠0 := by
  have hz : z+1≠0 := (mul_ne_zero_iff.mp
    (initial_axis_den_ne_of_sample_det_ne_zero z h d hr)).2
  have hD := central_graphD_ne_of_sample_det_ne_zero z h d hr
  rw [initial_chord_center_of_sample_det_ne_zero z h d hr] at hD ⊢
  rw [center_graphDt_eq z h d (centerDen_ne_of_sample_det_ne_zero z h d hr)]
  exact mul_ne_zero (neg_ne_zero.mpr hz) hD

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
