import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A trace certificate for the scalar of an affine inverse pencil.
The four selected diagonal entries are those used by the original
eight-dimensional reference normalization. Only two being nonzero is
needed; no spectral decomposition or choice of a root enters the proof.
-/
namespace Brent.Paper2.Nonlinear.AffineInverseScalarNonvanishing

open scoped BigOperators
variable {K : Type*} [Field K]
abbrev M8 := Matrix (Fin 8) (Fin 8) K

/-- An invertible affine pencil cannot have zero inverse scalar when
the complementary affine factor has the original half-block trace. -/
theorem scalar_nonzero_of_partial_trace
    (R RI B H J : M8 (K:=K)) (q c s : K) (e : Fin 4 → Fin 8)
    (h2 : (2 : K)≠0)
    (hH : H=((1 : M8 (K:=K))+c • B)*R)
    (hJ : J=RI*((1 : M8 (K:=K))+c • (s • (1 : M8 (K:=K))-B)))
    (hRI : R*RI=1) (hHJ : H*J=q • (1 : M8 (K:=K)))
    (hdet : H.det≠0)
    (htrace : (∑ i : Fin 4, B (e i) (e i))=2*s) : q≠0 := by
  intro hq
  have hunit : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr
    (isUnit_iff_ne_zero.mpr hdet)
  have hJzero : J=0 := hunit.mul_right_eq_zero.mp (by rw [hHJ,hq,zero_smul])
  have he : (1 : M8 (K:=K))+c • (s • (1 : M8 (K:=K))-B)=0 := by
    have hz := congrArg (fun X : M8 (K:=K) => R*X) hJzero
    change R*J=R*0 at hz
    rw [hJ,← mul_assoc,hRI,one_mul,mul_zero] at hz
    exact hz
  have ht := congrArg (fun X : M8 (K:=K) => ∑ i : Fin 4, X (e i) (e i)) he
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,Matrix.zero_apply,mul_one,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,htrace] at ht
  have hc : 2+c*s=0 := by
    apply (mul_eq_zero.mp (show (2 : K)*(2+c*s)=0 by linear_combination ht)).resolve_left h2
  have hz : (1 : M8 (K:=K))+c • B=0 := by
    calc
      _ = (2+c*s) • (1 : M8 (K:=K))-
          ((1 : M8 (K:=K))+c • (s • (1 : M8 (K:=K))-B)) := by
        ext i j
        simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
        ring
      _ = 0 := by rw [hc,zero_smul,he,sub_self]
  apply hdet
  rw [hH,hz,zero_mul,Matrix.det_zero (by infer_instance)]

end Brent.Paper2.Nonlinear.AffineInverseScalarNonvanishing
