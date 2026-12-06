import Brent.Paper2.Nonlinear.GraphSecantPolynomials

/-! Exact curve membership for the original ordered graph samples.

The original field division is total. When the leading chord coefficient
is zero, the original third-point formula returns its first endpoint.
The original axis formulas likewise return the origin when their own
denominators vanish. Thus curve membership requires no unit hypotheses.
Nonzero sample determinants and regularity remain separate statements.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate

open GraphAxisCertificate
variable {F : Type*} [Field F]

/-- The unchanged third-point formula preserves the curve even when
its leading coefficient vanishes. -/
theorem third_on_total (z h d : F) (p q : F × F)
    (hp : onCurve z h d p) (hq : onCurve z h d q) :
    onCurve z h d (third z h d p q) := by
  by_cases ha : chordA z h d p q=0
  · simpa [third,ha] using hp
  · exact third_on z h d p q hp hq ha

theorem p2_on_total (z h d : F) : onCurve z h d (p2 z) := by
  by_cases hz : 2*(z+1)=0
  · simp [p2,hz,onCurve,graphPhi,graphD,graphE]
  · exact p2_on z h d hz

theorem p3_on_total (z h d : F) : onCurve z h d (p3 h) := by
  by_cases hh : h=0
  · simp [p3,hh,onCurve,graphPhi,graphD,graphE]
  · exact p3_on z h d hh

theorem p4_on_total (z h d : F) : onCurve z h d (p4 z h d) :=
  third_on_total z h d (p2 z) (p3 h) (p2_on_total z h d) (p3_on_total z h d)

theorem p5_on_total (z h d : F) : onCurve z h d (p5 z h d) :=
  third_on_total z h d p1 (p4 z h d) (p1_on z h d) (p4_on_total z h d)

theorem p6_on_total (z h d : F) : onCurve z h d (p6 z h d) :=
  third_on_total z h d (p2 z) (p5 z h d) (p2_on_total z h d) (p5_on_total z h d)

theorem p7_on_total (z h d : F) : onCurve z h d (p7 z h d) :=
  third_on_total z h d p1 (p6 z h d) (p1_on z h d) (p6_on_total z h d)

/-- All six samples, in their original order, lie on the original
graph cubic over every field. -/
theorem samples_onCurve (z h d : F) (i : Fin 6) :
    onCurve z h d (samples z h d i) := by
  fin_cases i
  · exact p2_on_total z h d
  · exact p3_on_total z h d
  · exact p4_on_total z h d
  · exact p5_on_total z h d
  · exact p6_on_total z h d
  · exact p7_on_total z h d

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
