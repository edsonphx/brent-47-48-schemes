import Brent.Paper2.Nonlinear.CubicIdentityPhysical

/-! C195-E on the original physical chart.  Pure cubic polarization
makes the inverse normalized donor traces common; the quadratic
identity for the alternating product then identifies the mixed
cubic coefficient with the linear coefficient times refB. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicIdentity
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualMixedCubic ActualPureCubic ActualCubic
open ActualCrossReduction CrossComplement
open PhysicalReference (refR refU refB refJ0 refJ1)
open ActualNumerators
open CrossBoundary
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem actual_cubic_identity {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0) :
    (chartCoeff b l m).cdd=refB b m*(chartCoeff b l m).c := by
  let t := m-l
  let H (g : Fin 2) := axisH b g
  let S (g : Fin 2) := axisShift b l g
  let T (g : Fin 2) := axisShift b m g
  let F (g : Fin 2) := axisF b g
  let C (g : Fin 2) := inv (T g)*F g
  let q (g : Fin 2) := coeff (block (chartConstant b l m) g)
    (block (-refU b l) g) (block (refU b m) g)
  have u := o.graph.physical
  have hd := donorRefUnit b u o.donor
  have hz := ActualRulingRatio.cgDen_ne b o.graph
  have hshift (g : Fin 2) : T g=S g+t • (1 : M4 (K:=K)) :=
    axisShift_difference b l m g
  have hS (g : Fin 2) : (S g).det ≠ 0 := axisShift_unit b hd l o.shiftL g
  have hT (g : Fin 2) : (T g).det ≠ 0 := axisShift_unit b hd m o.shiftR g
  have hF (g : Fin 2) : (F g).det ≠ 0 := axisF_unit b hd o.Qunit hR hO g
  have hA (g : Fin 2) : block (chartConstant b l m) g=t • H g := by
    rw [chartConstant_eq,block_smul]
    rfl
  have hA' (g : Fin 2) : (t • (1 : M4 (K:=K)))*H g=t • H g := by
    rw [Matrix.smul_mul,one_mul]
  have hB' (g : Fin 2) : (-(inv (S g)*F g))*H g= -block (refU b l) g := by
    rw [Matrix.neg_mul]
    exact congrArg Neg.neg (refU_normalized_block b u hd hR hO l o.gramL o.shiftL g).symm
  have hC' (g : Fin 2) : C g*H g=block (refU b m) g :=
    (refU_normalized_block b u hd hR hO m o.gramR o.shiftR g).symm
  have hlin (g : Fin 2) :
      (q g).c=(H g).det*(t^3*(-Matrix.trace (inv (S g)*F g))) := by
    have h := coeff_c_right_mul (t • (1 : M4 (K:=K))) (-(inv (S g)*F g)) (C g) (H g)
    rw [hA' g,hB' g,hC' g,coeff_c_scalar_one,Matrix.trace_neg] at h
    simpa only [q,hA g,CubicRootExchange.block_neg] using h
  have hmix (g : Fin 2) :
      (q g).cdd=(H g).det*((C g).det*
        ((t*Matrix.trace (inv (F g)*T g))*(-(4+t*Matrix.trace (inv (S g))))+
          t*(Matrix.trace (inv (F g)*S g)+2*t*Matrix.trace (inv (F g))+
            t^2*Matrix.trace (inv (F g)*inv (S g))))) := by
    have hn := normalized_cdd (S g) (T g) (F g) t (hS g) (hT g) (hF g) (hshift g)
    change (coeff (t • (1 : M4 (K:=K))) (-(inv (S g)*F g)) (C g)).cdd=_ at hn
    have h := coeff_cdd_right_mul (t • (1 : M4 (K:=K))) (-(inv (S g)*F g)) (C g) (H g)
    rw [hA' g,hB' g,hC' g,hn] at h
    simpa only [q,hA g,CubicRootExchange.block_neg] using h
  have hH : (H 0).det=(H 1).det := axisH_common b u
  have hC : (C 0).det=(C 1).det :=
    normalized_det_common b u hd hz o.r o.Qunit hR hO m o.shiftR o.refR
  have hLtrace : Matrix.trace (inv (F 0)*S 0)=Matrix.trace (inv (F 1)*S 1) :=
    normalized_pure_trace b u hd hz o.r o.Qunit hR hO l o.shiftL o.refL o.gramL
  have hMtrace : Matrix.trace (inv (F 0)*T 0)=Matrix.trace (inv (F 1)*T 1) :=
    normalized_pure_trace b u hd hz o.r o.Qunit hR hO m o.shiftR o.refR o.gramR
  have hStrace : Matrix.trace (inv (S 0))=Matrix.trace (inv (S 1)) :=
    axisShift_inverse_trace_common o l o.shiftL
  have ht (g : Fin 2) : Matrix.trace (inv (F g)*T g)=
      Matrix.trace (inv (F g)*S g)+t*Matrix.trace (inv (F g)) := by
    rw [hshift g,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  have hFtrace : Matrix.trace (inv (F 0))=Matrix.trace (inv (F 1)) := by
    apply mul_left_cancel₀ (show t ≠ 0 from sub_ne_zero.mpr o.distinct.symm)
    linear_combination hMtrace-hLtrace-ht 0+ht 1
  have hρ := rho_common b u hd hz o.r hR hO l o.refL
  have hquad (g : Fin 2) :
      physicalRho b g • inv (F g)=axisSigma b g • (1 : M4 (K:=K))-F g ∧
        Matrix.trace (F g)=2*axisSigma b g ∧
        (F g).det=(physicalRho b g)^2 :=
    axisF_quadratic b u hd hz o.r o.Qunit hR hO g
  have hσ : axisSigma b 0=axisSigma b 1 := by
    have h0 := inverse_trace_half (F 0) (physicalRho b 0) (axisSigma b 0)
      (hquad 0).1 (hquad 0).2.1
    have h1 := inverse_trace_half (F 1) (physicalRho b 1) (axisSigma b 1)
      (hquad 1).1 (hquad 1).2.1
    rw [← hρ,← hFtrace] at h1
    exact mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num) (h0.symm.trans h1)
  have hw : physicalRho b 0*(Matrix.trace (inv (F 0)*inv (S 0))-
      Matrix.trace (inv (F 1)*inv (S 1)))=
      -(Matrix.trace (inv (S 0)*F 0)-Matrix.trace (inv (S 1)*F 1)) := by
    have h0 := inverse_trace_weighted (F 0) (inv (S 0)) (physicalRho b 0)
      (axisSigma b 0) (hquad 0).1
    have h1 := inverse_trace_weighted (F 1) (inv (S 1)) (physicalRho b 1)
      (axisSigma b 1) (hquad 1).1
    rw [← hρ,← hσ,← hStrace] at h1
    linear_combination h0-h1
  have hDρ : (C 0).det=physicalRho b 0*refB b m :=
    normalized_det_refB b u hd hz o.r o.Qunit hR hO m o.shiftR o.refR o.gramR 0
  have hdiff : (q 0).cdd-(q 1).cdd=(H 0).det*(C 0).det*
      (t^3*(Matrix.trace (inv (F 0)*inv (S 0))-
        Matrix.trace (inv (F 1)*inv (S 1)))) := by
    rw [hmix 0,hmix 1,← hH,← hC,← hMtrace,← hStrace,← hLtrace,← hFtrace]
    ring
  change (q 0).cdd-(q 1).cdd=refB b m*((q 0).c-(q 1).c)
  rw [hdiff,hlin 0,hlin 1,← hH,hDρ]
  linear_combination ((H 0).det*refB b m*t^3)*hw

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_swap_linear_mixed (A B C : M4 (K:=K)) :
    (coeff (-A) (-C) (-B)).c=(coeff A B C).d ∧
    (coeff (-A) (-C) (-B)).cdd=(coeff A B C).ccd := by
  constructor <;>
    simp [coeff,rowDet,SmallDet.det4,SmallDet.det3,Matrix.neg_apply,
      Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem chart_swap_linear_mixed (b : GraphBase K) (l m : K) :
    (chartCoeff b m l).c=(chartCoeff b l m).d ∧
    (chartCoeff b m l).cdd=(chartCoeff b l m).ccd := by
  have h (g : Fin 2) := coeff_swap_linear_mixed (block (chartConstant b l m) g)
    (block (-refU b l) g) (block (refU b m) g)
  simp only [CubicRootExchange.block_neg,neg_neg] at h
  constructor
  · simp only [chartCoeff,difference,CubicRootExchange.chartConstant_swap,CubicRootExchange.block_neg]
    rw [(h 0).1,(h 1).1]
  · simp only [chartCoeff,difference,CubicRootExchange.chartConstant_swap,CubicRootExchange.block_neg]
    rw [(h 0).2,(h 1).2]

theorem actual_cubic_identity_both {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0) :
    (chartCoeff b l m).cdd=refB b m*(chartCoeff b l m).c ∧
    (chartCoeff b l m).ccd=refB b l*(chartCoeff b l m).d := by
  have h := actual_cubic_identity o.swapped hR hO
  rw [(chart_swap_linear_mixed b l m).1,(chart_swap_linear_mixed b l m).2] at h
  exact ⟨actual_cubic_identity o hR hO,h⟩

theorem actual_subtraction_scalar_closed {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (hq : (chartCoeff b l m).ccd ≠ 0) :
    ((chartCoeff b l m).c/(chartCoeff b l m).ccd)*
      mixLeft (EtaArchive.actualSource b) l m 0 =
      mixRight (EtaArchive.actualSource b) l m 0/refB b m :=
  actual_subtraction_scalar o hq (actual_refB_units o).2
    (actual_cubic_identity o hR hO)

theorem actual_axis_equation4_closed {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (href : (ActualDonorDivision.Lrow b 1).det ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hq : (chartCoeff b l m).ccd ≠ 0) :
    leftMatrix b v l m h 0=
      CommutatorIdentities.cross (refR b m) (refJ1 b l)
        (R b.physical (oddIndex h))+
      CommutatorIdentities.cross (refR b m) (refJ0 b l) (oddDonorAxis b l m h)-
      (mixRight (EtaArchive.actualSource b) l m 0/refB b m) •
        CommutatorIdentities.cross (refU b m) (refJ1 b l)
          (R b.physical (oddIndex h)) :=
  actual_axis_equation4 o h hR hO href he hq (actual_refB_units o).2
    (actual_cubic_identity o hR hO)


/-- All three fixed reference units follow from the *existing* Gram
unit of a single physical chart. No extra marked nonvanishing premise
is needed for the fixed-gauge determinant identities. -/
theorem fixed_reference_units_of_open {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) :
    (R b.physical 1).det ≠ 0 ∧ (Om b.physical).det ≠ 0 ∧
      (ActualDonorDivision.Lrow b 1).det ≠ 0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hf : Lfull b l=ActualDonorDivision.Lrow b 1*shift (X b) l := by
    rw [ActualDonorCancellation.Lfull_affine,
      ActualDonorCancellation.Lrow_X b o.graph.physical hd,
      shift,Matrix.mul_add,Matrix.mul_smul,mul_one]
  have hg := o.gramL
  rw [hf,Matrix.det_mul] at hg
  have hrow : (ActualDonorDivision.Lrow b 1).det ≠ 0 := by
    intro hz
    apply hg
    rw [hz,zero_mul]
  have hp := hrow
  rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose] at hp
  refine ⟨?_,?_,hrow⟩
  · intro hz
    apply hp
    rw [hz,zero_mul]
  · intro hz
    apply hp
    rw [hz,mul_zero]

/-- Both root orders, with no separately assumed fixed reference
determinants. Retain the older theorem for downstream source compatibility. -/
theorem actual_cubic_identity_both_of_open {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) :
    (chartCoeff b l m).cdd=refB b m*(chartCoeff b l m).c ∧
    (chartCoeff b l m).ccd=refB b l*(chartCoeff b l m).d := by
  obtain ⟨hR,hO,_⟩ := fixed_reference_units_of_open o
  exact actual_cubic_identity_both o hR hO

/-- The axis equation now requires only the eta denominator and
the original mixed cubic pivot in addition to OpenChart. -/
theorem actual_axis_equation4_of_open {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (h : Fin 2)
    (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (hq : (chartCoeff b l m).ccd ≠ 0) :
    leftMatrix b v l m h 0=
      CommutatorIdentities.cross (refR b m) (refJ1 b l)
        (R b.physical (oddIndex h))+
      CommutatorIdentities.cross (refR b m) (refJ0 b l) (oddDonorAxis b l m h)-
      (mixRight (EtaArchive.actualSource b) l m 0/refB b m) •
        CommutatorIdentities.cross (refU b m) (refJ1 b l)
          (R b.physical (oddIndex h)) := by
  obtain ⟨hR,hO,href⟩ := fixed_reference_units_of_open o
  exact actual_axis_equation4_closed o h hR hO href he hq

/-- The physical chart supplies the eta denominator as well as the
fixed references; only the original cubic pivot remains explicit. -/
theorem actual_axis_equation4_from_chart {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (h : Fin 2)
    (hq : (chartCoeff b l m).ccd ≠ 0) :
    leftMatrix b v l m h 0=
      CommutatorIdentities.cross (refR b m) (refJ1 b l)
        (R b.physical (oddIndex h))+
      CommutatorIdentities.cross (refR b m) (refJ0 b l) (oddDonorAxis b l m h)-
      (mixRight (EtaArchive.actualSource b) l m 0/refB b m) •
        CommutatorIdentities.cross (refU b m) (refJ1 b l)
          (R b.physical (oddIndex h)) :=
  actual_axis_equation4_of_open o h o.etaDen hq

end
end Brent.Paper2.Nonlinear.Receiving.CubicIdentity
