import Brent.Paper2.Nonlinear.GraphSecantCenter
import Brent.Paper2.Nonlinear.GraphSecantSampleRank

/-! The original six-point rank certificate already supplies all
denominators needed to identify its central sample. This works over
every field with the original total division operations: any failed
initial chord denominator would repeat the first sample row. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate

variable {F : Type*} [Field F]

/-- Repeated original sample points give repeated evaluation rows. -/
theorem sample_det_zero_of_repeated_points (z h d : F) {i j : Fin 6}
    (hij : i≠j) (hp : samples z h d i=samples z h d j) :
    (sampleMatrix z h d).det=0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp only [sampleMatrix,hp]

/-- A zero leading coefficient makes the original totalized chord
return its first endpoint, contradicting the original sample rank. -/
theorem initial_chord_leading_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    chordA z h d (p2 z) (p3 h)≠0 := by
  intro ha
  apply hr
  apply sample_det_zero_of_repeated_points z h d (i:=0) (j:=2) (by decide)
  change p2 z=p4 z h d
  simp only [p4,third,ha,div_zero,zero_mul,add_zero]

/-- A zero linear coefficient also repeats the first original row. -/
theorem initial_chord_linear_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    chordC z h d (p2 z) (p3 h)≠0 := by
  intro hc
  apply hr
  apply sample_det_zero_of_repeated_points z h d (i:=0) (j:=2) (by decide)
  change p2 z=p4 z h d
  simp only [p4,third,hc,zero_div,zero_mul,add_zero]

/-- The second seed cannot be the origin, since its vertical chord
would then have zero linear coefficient. -/
theorem initial_axis_coordinate_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : (p2 z).1≠0 := by
  intro ha
  have hp : p2 z=(0,0) := Prod.ext ha rfl
  apply initial_chord_linear_ne_of_sample_det_ne_zero z h d hr
  rw [hp]
  simp [chordC,p3,graphE,graphD]

/-- Nonsingularity itself supplies the original seed denominator,
including the fact that two is nonzero in the ambient field. -/
theorem initial_axis_den_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : 2*(z+1)≠0 := by
  intro hz
  apply initial_axis_coordinate_ne_of_sample_det_ne_zero z h d hr
  simp [p2,hz]

/-- The original gauge-center denominator is forced by the same
sample rank, without a separate physical openness premise. -/
theorem centerDen_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : centerDen z h d≠0 := by
  obtain ⟨h2,hz⟩ := mul_ne_zero_iff.mp
    (initial_axis_den_ne_of_sample_det_ne_zero z h d hr)
  have hh := trace_ne_zero_of_sample_det_ne_zero z h d hr
  intro hd
  apply initial_chord_leading_ne_of_sample_det_ne_zero z h d hr
  rw [initial_chord_leading_of_two_ne_zero z h d h2 hz hh,hd,zero_div]

/-- The central original sample is the original gauge center over
every field whenever the six-point sample determinant is nonzero. -/
theorem initial_chord_center_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : p4 z h d=center z h d := by
  obtain ⟨h2,hz⟩ := mul_ne_zero_iff.mp
    (initial_axis_den_ne_of_sample_det_ne_zero z h d hr)
  exact initial_chord_center_of_two_ne_zero z h d h2 hz
    (trace_ne_zero_of_sample_det_ne_zero z h d hr)
    (centerDen_ne_of_sample_det_ne_zero z h d hr)

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
