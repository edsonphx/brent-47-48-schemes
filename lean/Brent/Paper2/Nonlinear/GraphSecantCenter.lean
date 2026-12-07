import Brent.Paper2.Nonlinear.GraphSecantPolynomials

/-! Exact identification of the third graph chord point with the
original even gauge center. These certificates are separated from the
cubic chord proof so their kernel checks have independent memory budgets.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate

section Center
variable {F : Type*} [Field F]

/-- The denominator used by the original even reflection gauge. -/
def centerDen (z h d : F) : F := 4*d*(z+1)^2-h^2*z*(z+2)

/-- The original graph gauge center in the intrinsic plane coordinates. -/
def center (z h d : F) : F × F :=
  (-2*d*(z+1)*(z+2)/centerDen z h d,
    h*z*(z+2)/centerDen z h d)

private theorem axis_chord_leading (z h d a t : F) (ht : h*t = -1) :
    chordA z h d (a,0) (0,t) =
      (a*(a+1)+d*t^2)*(z*(-2*a-1)-2*a) := by
  have hat : h*(-a)*t = a := by
    calc
      h*(-a)*t = (-a)*(h*t) := by ring
      _ = a := by rw [ht]; ring
  simp only [chordA,graphE,sub_zero,zero_sub,hat,ht]
  ring

private theorem axis_chord_linear (z h d a t : F) (ht : h*t = -1) :
    chordC z h d (a,0) (0,t) =
      -a*(a+1)*(6*a*(z+1)+3*z+4) := by
  have hat : h*(a*t) = -a := by
    calc
      h*(a*t) = a*(h*t) := by ring
      _ = -a := by rw [ht,mul_neg_one]
  simp only [chordC,graphE,graphD,sub_zero,zero_sub,pow_two,
    mul_zero,zero_mul,add_zero,hat,ht]
  ring

/-- The leading chord coefficient has only the original gauge
center denominator in its numerator whenever two is nonzero. -/
theorem initial_chord_leading_of_two_ne_zero (z h d : F) (h2 : (2 : F)≠0)
    (hz : z+1≠0) (hh : h≠0) :
    chordA z h d (p2 z) (p3 h) = centerDen z h d/(2*h^2*(z+1)^2) := by
  let a := -(z+2)/(2*(z+1))
  have ht : h*(-1/h) = (-1 : F) := mul_div_cancel₀ _ hh
  have ha : 2*(z+1)*a = -(z+2) := by
    dsimp [a]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 hz)
  have hf : z*(-2*a-1)-2*a = 2 := by
    calc
      z*(-2*a-1)-2*a = -(2*(z+1)*a)-z := by ring
      _ = 2 := by rw [ha]; ring
  change chordA z h d (a,0) (0,-1/h) = _
  rw [axis_chord_leading z h d a (-1/h) ht,hf]
  dsimp [a,centerDen]
  field_simp [h2,hz,hh] <;> ring

/-- The linear chord coefficient is independent of the graph trace
and determinant after the original denominators are canceled. Only
the explicit two-unit condition is needed on the field. -/
theorem initial_chord_linear_of_two_ne_zero (z h d : F) (h2 : (2 : F)≠0)
    (hz : z+1≠0) (hh : h≠0) :
    chordC z h d (p2 z) (p3 h) = -z*(z+2)/(2*(z+1)^2) := by
  let a := -(z+2)/(2*(z+1))
  have ht : h*(-1/h) = (-1 : F) := mul_div_cancel₀ _ hh
  have ha : 2*(z+1)*a = -(z+2) := by
    dsimp [a]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 hz)
  have hf : 6*a*(z+1)+3*z+4 = -2 := by
    calc
      6*a*(z+1)+3*z+4 = 3*(2*(z+1)*a)+3*z+4 := by ring
      _ = -2 := by rw [ha]; ring
  change chordC z h d (a,0) (0,-1/h) = _
  rw [axis_chord_linear z h d a (-1/h) ht,hf]
  dsimp [a]
  field_simp [h2,hz] <;> ring

/-- The parameter of the first secant is a single ratio with the
original gauge denominator over every field where two is nonzero. -/
theorem initial_chord_parameter_of_two_ne_zero (z h d : F) (h2 : (2 : F)≠0)
    (hz : z+1≠0) (hh : h≠0)
    (hden : centerDen z h d≠0) :
    chordC z h d (p2 z) (p3 h) / chordA z h d (p2 z) (p3 h) =
      -h^2*z*(z+2)/centerDen z h d := by
  rw [initial_chord_leading_of_two_ne_zero z h d h2 hz hh,
    initial_chord_linear_of_two_ne_zero z h d h2 hz hh]
  field_simp [h2,hz,hh,hden] <;> ring

/-- The third chord point is exactly the fixed physical gauge center.
This identity holds separately in every field where two is nonzero;
no characteristic-zero lifting or graph-commutator hypothesis is used. -/
theorem initial_chord_center_of_two_ne_zero (z h d : F) (h2 : (2 : F)≠0)
    (hz : z+1≠0) (hh : h≠0)
    (hden : centerDen z h d≠0) :
    p4 z h d = center z h d := by
  unfold p4 third
  rw [initial_chord_parameter_of_two_ne_zero z h d h2 hz hh hden]
  have hk : 1-(-h^2*z*(z+2)/centerDen z h d) =
      4*d*(z+1)^2/centerDen z h d := by
    field_simp [hden] <;> simp only [centerDen] <;> ring
  apply Prod.ext <;> simp only [p2,p3,center]
  · calc
      -(z+2)/(2*(z+1)) + (-h^2*z*(z+2)/centerDen z h d) *
          (0- -(z+2)/(2*(z+1))) =
        (-(z+2)/(2*(z+1)))*(1-(-h^2*z*(z+2)/centerDen z h d)) := by ring
      _ = _ := by
        rw [hk]
        field_simp [h2,hz,hden] <;> ring
  · field_simp [hh,hden] <;> ring

variable [CharZero F]

/-- Characteristic-zero specialization with the original statement. -/
theorem initial_chord_leading (z h d : F) (hz : z+1≠0) (hh : h≠0) :
    chordA z h d (p2 z) (p3 h) = centerDen z h d/(2*h^2*(z+1)^2) :=
  initial_chord_leading_of_two_ne_zero z h d two_ne_zero hz hh

/-- Characteristic-zero specialization with the original statement. -/
theorem initial_chord_linear (z h d : F) (hz : z+1≠0) (hh : h≠0) :
    chordC z h d (p2 z) (p3 h) = -z*(z+2)/(2*(z+1)^2) :=
  initial_chord_linear_of_two_ne_zero z h d two_ne_zero hz hh

/-- Characteristic-zero specialization with the original statement. -/
theorem initial_chord_parameter (z h d : F) (hz : z+1≠0) (hh : h≠0)
    (hden : centerDen z h d≠0) :
    chordC z h d (p2 z) (p3 h) / chordA z h d (p2 z) (p3 h) =
      -h^2*z*(z+2)/centerDen z h d :=
  initial_chord_parameter_of_two_ne_zero z h d two_ne_zero hz hh hden

/-- Characteristic-zero specialization with the original statement. -/
theorem initial_chord_center (z h d : F) (hz : z+1≠0) (hh : h≠0)
    (hden : centerDen z h d≠0) :
    p4 z h d = center z h d :=
  initial_chord_center_of_two_ne_zero z h d two_ne_zero hz hh hden


end Center
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
