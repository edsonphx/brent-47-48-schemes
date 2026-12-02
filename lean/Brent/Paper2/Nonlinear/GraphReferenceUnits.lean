import Brent.Paper2.Nonlinear.PhysicalGraphMatrices
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The original even and odd graph reference matrices have the same
nonzero determinant on the physical source open. -/
namespace Brent.Paper2.Nonlinear.Receiving
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

namespace GraphDivisibility

theorem rawQ_det (A T : K) (hA : A+1≠0) (hQ : A+T≠0) :
    det (MarkedGraph.rawQ A T)=4*A*(A+T^2)^2/(A+T)^4 := by
  simp [det,MarkedGraph.rawQ,ActualGraph.q]
  field_simp [hA,hQ] <;> ring

end GraphDivisibility

namespace GraphReferenceUnits
open PhysicalSource GraphReflection

theorem rawQ_nonzero (A T : K) (hA : A≠0) (hA1 : A+1≠0)
    (hk : A+T^2≠0) (hp : A+T≠0) :
    (MarkedGraph.rawQ A T).det≠0 := by
  rw [Matrix.det_fin_two]
  change det (MarkedGraph.rawQ A T)≠0
  rw [GraphDivisibility.rawQ_det A T hA1 hp]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA)
    (pow_ne_zero 2 hk)) (pow_ne_zero 4 hp)

theorem had_rawQ_det (p : Base K) (hA1 : p.A+1≠0)
    (hp : p.A+p.T≠0) (hm : p.A-p.T≠0) (ht : p.T+1≠0) :
    (had p (MarkedGraph.rawQ p.A p.T)).det=
      4*p.A*(p.A+p.T^2)^2/(p.A+p.T)^4 := by
  rw [Matrix.det_fin_two]
  simp [had,MarkedGraph.had,MarkedGraph.rawQ,ActualGraph.q]
  field_simp [hA1,hp,hm,ht] <;> ring

theorem had_rawQ_nonzero (p : Base K) (hA : p.A≠0) (hA1 : p.A+1≠0)
    (hk : p.A+p.T^2≠0) (hp : p.A+p.T≠0)
    (hm : p.A-p.T≠0) (ht : p.T+1≠0) :
    (had p (MarkedGraph.rawQ p.A p.T)).det≠0 := by
  rw [had_rawQ_det p hA1 hp hm ht]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA)
    (pow_ne_zero 2 hk)) (pow_ne_zero 4 hp)

end GraphReferenceUnits
end Brent.Paper2.Nonlinear.Receiving
