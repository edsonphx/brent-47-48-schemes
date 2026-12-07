import Brent.Paper2.Nonlinear.GraphCentralSampleUnits
import Brent.Paper2.Nonlinear.GraphCenterCurve

/-! Exact central linear-denominator certificate for the original chord
chain. The displayed scalar polynomial is a factor of the original second
chord denominator. All units used to cancel its factors follow from the
original sample rank. The final contradiction repeats the original p5 row
at p6; it does not change the curve, samples, or physical normalization. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate

variable {F : Type*} [Field F]

/-- The remaining scalar factor of the original second chord. -/
def middleChordDen (z h d : F) : F :=
  4*d*(z+1)^2-h^2*(z+2)^2

theorem chordC_p1_formula (z h d : F) (q : F × F) :
    chordC z h d p1 q = z*(q.1+1+h*q.2) := by
  dsimp only [chordC,p1,graphD,graphE]
  ring

theorem center_graphD_value (z h d : F) (hd : centerDen z h d≠0) :
    graphD h d (center z h d).1 (center z h d).2 =
      d*z^2/centerDen z h d := by
  rw [graphD,center_graphE,center_linear_of_denominator_ne z h d hd]
  field_simp [hd] <;> ring

/-- Exact leading coefficient of the unchanged second chord. -/
theorem center_second_chord_leading (z h d : F) (hd : centerDen z h d≠0) :
    chordA z h d p1 (center z h d) =
      d*z^3*middleChordDen z h d/(centerDen z h d)^2 := by
  rw [chordA_p1_factor,center_graphD_value z h d hd]
  dsimp only [center]
  field_simp [hd] <;> simp only [centerDen,middleChordDen] <;> ring

/-- Exact linear coefficient of the unchanged second chord. -/
theorem center_second_chord_linear (z h d : F) (hd : centerDen z h d≠0) :
    chordC z h d p1 (center z h d) =
      2*d*z^2*(z+1)/centerDen z h d := by
  rw [chordC_p1_formula]
  dsimp only [center]
  field_simp [hd] <;> simp only [centerDen] <;> ring

theorem middle_chord_den_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : middleChordDen z h d≠0 := by
  have ha := second_chord_leading_ne_of_sample_det_ne_zero z h d hr
  rw [initial_chord_center_of_sample_det_ne_zero z h d hr,
    center_second_chord_leading z h d
      (centerDen_ne_of_sample_det_ne_zero z h d hr)] at ha
  intro hm
  apply ha
  simp only [hm,mul_zero,zero_div]

theorem determinant_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : d≠0 := by
  have hD := central_graphD_ne_of_sample_det_ne_zero z h d hr
  rw [initial_chord_center_of_sample_det_ne_zero z h d hr,
    center_graphD_value z h d (centerDen_ne_of_sample_det_ne_zero z h d hr)] at hD
  intro hd
  apply hD
  simp only [hd,zero_mul,zero_div]

theorem coordinate_z_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : z≠0 := by
  have hD := central_graphD_ne_of_sample_det_ne_zero z h d hr
  rw [initial_chord_center_of_sample_det_ne_zero z h d hr,
    center_graphD_value z h d (centerDen_ne_of_sample_det_ne_zero z h d hr)] at hD
  intro hz
  apply hD
  simp only [hz,zero_pow (by decide : 2≠0),mul_zero,zero_div]

/-- The original p5 after cancellation of rank-certified factors. -/
theorem p5_coordinates_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    p5 z h d =
      (-h^2*z*(z+2)/middleChordDen z h d,
        2*h*(z+1)*(z+2)/middleChordDen z h d) := by
  have hL := centerDen_ne_of_sample_det_ne_zero z h d hr
  have hM := middle_chord_den_ne_of_sample_det_ne_zero z h d hr
  have hd := determinant_ne_of_sample_det_ne_zero z h d hr
  have hz := coordinate_z_ne_of_sample_det_ne_zero z h d hr
  unfold p5 third
  rw [initial_chord_center_of_sample_det_ne_zero z h d hr,
    center_second_chord_leading z h d hL,center_second_chord_linear z h d hL]
  apply Prod.ext <;> dsimp only [p1,center]
  all_goals field_simp [hL,hM,hd,hz] <;>
    simp only [centerDen,middleChordDen] <;> ring

/-- A zero central linear denominator makes the third chord parameter
equal to one, hence returns the original p5 at p6. -/
theorem third_chord_linear_sub_leading (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    chordC z h d (p2 z) (p5 z h d)-chordA z h d (p2 z) (p5 z h d) =
      ((z+2)^2*(centerDen z h d)^2/(2*(middleChordDen z h d)^2))*
        graphLg z h (p4 z h d).1 (p4 z h d).2 := by
  have hL := centerDen_ne_of_sample_det_ne_zero z h d hr
  have hM := middle_chord_den_ne_of_sample_det_ne_zero z h d hr
  obtain ⟨h2,hz⟩ := mul_ne_zero_iff.mp
    (initial_axis_den_ne_of_sample_det_ne_zero z h d hr)
  rw [p5_coordinates_of_sample_det_ne_zero z h d hr,
    initial_chord_center_of_sample_det_ne_zero z h d hr]
  dsimp only [p2,center,chordC,chordA,graphE,graphD,graphLg]
  field_simp [hL,hM,h2,hz] <;> simp only [centerDen,middleChordDen] <;> ring

theorem third_chord_linear_ne_leading_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    chordC z h d (p2 z) (p5 z h d)≠chordA z h d (p2 z) (p5 z h d) := by
  intro hc
  apply hr
  apply sample_det_zero_of_repeated_points z h d (i:=3) (j:=4) (by decide)
  change p5 z h d=p6 z h d
  have ha := third_chord_leading_ne_of_sample_det_ne_zero z h d hr
  unfold p6 third
  rw [hc,div_self ha]
  apply Prod.ext <;> dsimp only <;> ring

/-- The central original linear denominator is already forced by the
original six-sample rank, over every field. -/
theorem central_graphLg_ne_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) :
    graphLg z h (p4 z h d).1 (p4 z h d).2≠0 := by
  intro hl
  apply third_chord_linear_ne_leading_of_sample_det_ne_zero z h d hr
  apply sub_eq_zero.mp
  rw [third_chord_linear_sub_leading z h d hr,hl,mul_zero]

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
