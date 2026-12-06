import Brent.Paper2.Nonlinear.GraphSecantRegularity
import Brent.Paper2.Nonlinear.GraphSecantRankCenter
import Brent.Paper2.Nonlinear.GraphSecantRankDenominators

/-! Use the original residue sample rank to supply five of the six
denominators in the original regular chord construction. The final
chord denominator remains explicit. The residue determinant is checked
before regularity is transported; no generic-rank circularity or lifting
of a residue vanishing identity is involved. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open ModularRegularAt

noncomputable section
variable {R F E : Type*} [CommRing R] [Field F] [Field E]
variable (C : Context R F E)

/-- The original residue rank supplies the two seed denominators
and the first three chord denominators in their original order. -/
theorem samples_at_of_residue_rank {z h d : F} {z0 h0 d0 : E}
    (hz : At C z z0) (hh : At C h h0) (hd : At C d d0)
    (hr : (sampleMatrix z0 h0 d0).det≠0)
    (h7 : chordA z0 h0 d0 p1 (p6 z0 h0 d0)≠0) :
    ∀ i : Fin 6, PointAt C (samples z h d i) (samples z0 h0 d0 i) :=
  samples_at C hz hh hd
    (initial_axis_den_ne_of_sample_det_ne_zero z0 h0 d0 hr)
    (trace_ne_zero_of_sample_det_ne_zero z0 h0 d0 hr)
    (initial_chord_leading_ne_of_sample_det_ne_zero z0 h0 d0 hr)
    (second_chord_leading_ne_of_sample_det_ne_zero z0 h0 d0 hr)
    (third_chord_leading_ne_of_sample_det_ne_zero z0 h0 d0 hr) h7

/-- Transfer the original sample determinant through the common
coefficient ring after all six original samples have regular lifts. -/
theorem sample_det_ne_of_residue_rank {z h d : F} {z0 h0 d0 : E}
    (hz : At C z z0) (hh : At C h h0) (hd : At C d d0)
    (hr : (sampleMatrix z0 h0 d0).det≠0)
    (h7 : chordA z0 h0 d0 p1 (p6 z0 h0 d0)≠0) :
    (sampleMatrix z h d).det≠0 :=
  sampleMatrix_det_ne_of_regular C
    (samples_at_of_residue_rank C hz hh hd hr h7) hr

end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
