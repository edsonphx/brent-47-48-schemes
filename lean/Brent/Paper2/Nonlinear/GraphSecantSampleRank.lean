import Brent.Paper2.Nonlinear.GraphSecantPolynomials
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-! A nonsingular original graph sample matrix already certifies that
the graph trace is nonzero. No additional residue certificate is needed
to use the exact graph gauge center. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate

variable {F : Type*} [Field F]

/-- The original third-point construction preserves the horizontal
axis even when its chord denominator vanishes. -/
theorem third_preserves_horizontal_axis (z h d : F) (p q : F × F)
    (hp : p.2=0) (hq : q.2=0) : (third z h d p q).2=0 := by
  simp only [third,hp,hq,sub_self,mul_zero,add_zero]

/-- When the trace vanishes, all six original samples lie on the
horizontal axis. This uses the original total field operations. -/
theorem samples_second_zero_of_trace_zero (z d : F) (i : Fin 6) :
    (samples z 0 d i).2=0 := by
  have h1 : (p1 : F × F).2=0 := rfl
  have h2 : (p2 z).2=0 := rfl
  have h3 : (p3 (0 : F)).2=0 := by simp [p3]
  have h4 : (p4 z 0 d).2=0 :=
    third_preserves_horizontal_axis z 0 d _ _ h2 h3
  have h5 : (p5 z 0 d).2=0 :=
    third_preserves_horizontal_axis z 0 d _ _ h1 h4
  have h6 : (p6 z 0 d).2=0 :=
    third_preserves_horizontal_axis z 0 d _ _ h2 h5
  have h7 : (p7 z 0 d).2=0 :=
    third_preserves_horizontal_axis z 0 d _ _ h1 h6
  fin_cases i <;> first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

/-- The trace-zero sample matrix has an identically zero coordinate
column, so its determinant vanishes exactly. -/
theorem sample_det_zero_of_trace_zero (z d : F) :
    (sampleMatrix z 0 d).det=0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero (2 : Fin 6)
  intro i
  change (samples z 0 d i).2=0
  exact samples_second_zero_of_trace_zero z d i

/-- The existing sample-rank certificate supplies the trace unit
needed by the first-chord center identity. -/
theorem trace_ne_zero_of_sample_det_ne_zero (z h d : F)
    (hr : (sampleMatrix z h d).det≠0) : h≠0 := by
  intro hh
  subst h
  exact hr (sample_det_zero_of_trace_zero z d)

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
