import Brent.Paper2.Nonlinear.GraphSecantCenter

/-! Exact values of the original graph polynomial at its physical gauge
center. The curve identity remains valid when the center denominator is
zero, because the totalized field division then gives the original origin.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate

section CenterCurve
variable {F : Type*} [Field F]

/-- The quadratic graph form at the original center has one canceled
factor of the original denominator. -/
theorem center_graphE (z h d : F) :
    graphE h d (center z h d).1 (center z h d).2 =
      d*(z+2)^2/centerDen z h d := by
  by_cases hd : centerDen z h d=0
  · simp [center,graphE,hd]
  · dsimp only [center,graphE]
    field_simp [hd] <;> simp only [centerDen] <;> ring

/-- The linear factor at the original center on its denominator open. -/
theorem center_linear_of_denominator_ne (z h d : F)
    (hd : centerDen z h d≠0) :
    1+2*(center z h d).1+h*(center z h d).2 =
      -4*d*(z+1)/centerDen z h d := by
  dsimp only [center]
  field_simp [hd] <;> simp only [centerDen] <;> ring

/-- The original physical gauge center lies on the original graph
cubic over every field. No two-unit or denominator condition is needed. -/
theorem center_onCurve (z h d : F) : onCurve z h d (center z h d) := by
  by_cases hd : centerDen z h d=0
  · simp [onCurve,center,hd,graphPhi,graphD,graphE]
  · simp only [onCurve,graphPhi,graphD,center_graphE,
      center_linear_of_denominator_ne z h d hd]
    dsimp only [center]
    field_simp [hd] <;> ring

end CenterCurve
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
