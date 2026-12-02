import Brent.Paper2.Nonlinear.Agent38ComplementBindingElimination

/-! Exact coefficient-level repair of the complementary-minor reduction.
The two-root test is reduced to fixed-source coefficient equations.
The Mobius defect is retained explicitly rather than silently assuming
the boundary scalar identity. No interpolation or modular lifting. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource SpectralCofactorSource CubicBalance ActualCrossReduction
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The missing scalar relation has exactly this additive defect.
No determinant, root separation or Mobius denominator is inverted. -/
theorem commonPoly_mobius_defect (d : AxisData K) (p n x y : K)
    (hy : (1+p*x)*y=n-x) :
    (commonPoly d p n).map (Polynomial.evalRingHom x)=
      (1+p*x) • (bilinear d x y+(d.ec-x*d.ea) • adjQuadratic d y) +
      (x*(1+p*x)*(d.ea+p*d.ec)) • adjQuadratic d y := by
  have hyy : (1+p*x)^2*y^2=(n-x)^2 := by
    rw [← hy]
    ring
  rw [commonPoly_eval]
  simp only [coeff0,coeff1,coeff2,bilinear,adjQuadratic,
    smul_add,smul_sub,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination
    -(b01 d i j+x*b11 d i j+d.ec*(1+p*x)*c1 d i j)*hy-
    d.ec*c2 d i j*hyy

/-- The exact antisymmetric evaluation is controlled by ONE fixed
matrix. This formula holds even if the two evaluation arguments
coincide; only its converse needs distinct roots. -/
theorem commonPoly_eval_difference (d : AxisData K) (p n l m : K) :
    (commonPoly d p n).map (Polynomial.evalRingHom l)-
      (commonPoly d p n).map (Polynomial.evalRingHom m)=
    (l-m) • (coeff1 d p n+(l+m) • coeff2 d p) := by
  rw [commonPoly_eval d p n l, commonPoly_eval d p n m]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Simultaneous vanishing is equivalent to the two Vieta
coefficient equations. The leading coefficient is not assumed
nonzero, so the lower-degree and zero cases are included. -/
theorem commonPoly_two_root_coefficients (d : AxisData K) (p n l m : K)
    (hne : l≠m) :
    ((commonPoly d p n).map (Polynomial.evalRingHom l)=0 ∧
      (commonPoly d p n).map (Polynomial.evalRingHom m)=0) ↔
    (coeff1 d p n=(-(l+m)) • coeff2 d p ∧
      coeff0 d n=(l*m) • coeff2 d p) := by
  rw [commonPoly_eval d p n l, commonPoly_eval d p n m]
  constructor
  · rintro ⟨hl,hm⟩
    have hlin : coeff1 d p n=(-(l+m)) • coeff2 d p := by
      ext i j
      have hl' := congrArg (fun M : M4 (K:=K) => M i j) hl
      have hm' := congrArg (fun M : M4 (K:=K) => M i j) hm
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,
        smul_eq_mul] at hl' hm' ⊢
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination hl'-hm'
    refine ⟨hlin, ?_⟩
    ext i j
    have hl' := congrArg (fun M : M4 (K:=K) => M i j) hl
    have hc' := congrArg (fun M : M4 (K:=K) => M i j) hlin
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,
      smul_eq_mul] at hl' hc' ⊢
    linear_combination hl'-l*hc'
  · rintro ⟨hlin,hconst⟩
    rw [hlin,hconst]
    constructor <;> ext i j <;>
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,
        smul_eq_mul] <;> ring

/-- Once the actual left axis vanishes, the other root is controlled
by the antisymmetric coefficient alone. This avoids a second
physical inverse calculation and does not assume the right zero. -/
theorem commonPoly_right_of_left (d : AxisData K) (p n l m : K)
    (hl : (commonPoly d p n).map (Polynomial.evalRingHom l)=0)
    (hc : coeff1 d p n+(l+m) • coeff2 d p=0) :
    (commonPoly d p n).map (Polynomial.evalRingHom m)=0 := by
  have h := commonPoly_eval_difference d p n l m
  rw [hl,hc,smul_zero,zero_sub] at h
  exact neg_eq_zero.mp h

/-- Apply the fixed-source test to the actual complementary minors,
using the previously established physical normalization and cubic
identity, not an additional physical binding hypothesis. -/
theorem actual_axes_iff_fixed_coefficients {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    (blockAt (leftMatrix b v l m h 0) g k=0 ∧
      blockAt (rightMatrix b v l m h 1) g k=0) ↔
    (coeff1 (actualAxisData b h g k) (PhysicalReference.rulingRatio b)
        (-(cg b.physical+b.A*PhysicalReference.rulingRatio b))=
      (-(l+m)) • coeff2 (actualAxisData b h g k) (PhysicalReference.rulingRatio b) ∧
      coeff0 (actualAxisData b h g k)
        (-(cg b.physical+b.A*PhysicalReference.rulingRatio b))=
      (l*m) • coeff2 (actualAxisData b h g k) (PhysicalReference.rulingRatio b)) := by
  obtain ⟨hl,hm⟩ := actualCommonPoly_zero_iff_blocks o h g k hR hO he hq
  have hc := commonPoly_two_root_coefficients (actualAxisData b h g k)
    (PhysicalReference.rulingRatio b)
    (-(cg b.physical+b.A*PhysicalReference.rulingRatio b)) l m o.distinct
  change (_ ∧ _) ↔ _ at hc
  exact (and_congr hl hm).symm.trans hc

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
