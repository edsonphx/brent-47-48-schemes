import Brent.Paper2.Nonlinear.ActualCrossSpectralRows
import Brent.Paper2.Nonlinear.WeightedCrossRank

/-! Identify the actual determinant equation in every target
coefficient ring with the chartCoeff polynomial. The homogeneous
degree-four cancellation is transported coefficient by coefficient,
not by testing points of the target ring. -/
namespace Brent.Paper2.Nonlinear.Receiving.MappedActualCubic
open PhysicalSource CubicBalance ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows
open PhysicalReference (refR refU)
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

set_option maxHeartbeats 0 in
theorem homogeneous_map (f : K →+* A) (B C : M4 (K:=K)) (c d : A) :
    SmallDet.det4 (c • B.map f+d • C.map f)=
      ∑ i : Fin 5,f (RulingDeterminant.coefficient B C i)*c^(4-i.val)*d^i.val := by
  simp [RulingDeterminant.coefficient,RulingDeterminant.rowChoose,
    SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,Matrix.map_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- Equality of homogeneous quartic determinants over the source
field gives equality of all five coefficients by exact interpolation.
The hypothesis is a theorem for every t, not a modular sample. -/
theorem homogeneous_coeff_equal (B C E F : M4 (K:=K))
    (h : ∀ t : K, SmallDet.det4 (B+t • C)=SmallDet.det4 (E+t • F)) :
    ∀ i : Fin 5,RulingDeterminant.coefficient B C i=
      RulingDeterminant.coefficient E F i := by
  let a (i : Fin 5) := RulingDeterminant.coefficient B C i-
    RulingDeterminant.coefficient E F i
  have he (t : K) : a 0+a 1*t+a 2*t^2+a 3*t^3+a 4*t^4=0 := by
    have h1 := homogeneous_map (RingHom.id K) B C 1 t
    have h2 := homogeneous_map (RingHom.id K) E F 1 t
    simp only [one_smul,Matrix.map_id,RingHom.id_apply,one_pow,mul_one,
      Fin.sum_univ_succ] at h1 h2
    have ht := h t
    dsimp [a]
    linear_combination ht-h1+h2
  have h0 := he 0
  have h1 := he 1
  have hm1 := he (-1)
  have h2 := he 2
  have hm2 := he (-2)
  norm_num at h0 h1 hm1 h2 hm2
  have z0 : a 0=0 := h0
  have z1 : a 1=0 := by
    linear_combination (2/3)*(h1-hm1)-(1/12)*(h2-hm2)
  have z2 : a 2=0 := by
    linear_combination -(5/4)*h0+(2/3)*(h1+hm1)-(1/24)*(h2+hm2)
  have z3 : a 3=0 := by
    linear_combination -(1/6)*(h1-hm1)+(1/12)*(h2-hm2)
  have z4 : a 4=0 := by
    linear_combination (1/4)*h0-(1/6)*(h1+hm1)+(1/24)*(h2+hm2)
  intro i
  apply sub_eq_zero.mp
  change a i=0
  fin_cases i <;> assumption

theorem mapped_top_balanced (f : K →+* A) {b : GraphBase K}
    {v : Input K} {l m : K} (o : OpenChart b v l m) (c d : A) :
    SmallDet.det4 (c • (block (-refU b l) 0).map f+d • (block (refU b m) 0).map f)=
      SmallDet.det4 (c • (block (-refU b l) 1).map f+d • (block (refU b m) 1).map f) := by
  rw [homogeneous_map,homogeneous_map]
  have hs := S_factor (EtaArchive.actualSource b) v l m o.sum o.prod
  have ht (t : K) :
      SmallDet.det4 (block (-refU b l) 0+t • block (refU b m) 0)=
      SmallDet.det4 (block (-refU b l) 1+t • block (refU b m) 1) := by
    have h := top_balanced (EtaArchive.actualSource b) v l m 1 t
      o.graph.physical o.donor o.intertwiner hs o.shiftL o.shiftR o.gramL o.gramR
    simpa only [balanced,one_smul,block_add,block_smul,SmallDet.det4_eq] using h
  have h := homogeneous_coeff_equal _ _ _ _ ht
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

set_option maxHeartbeats 0 in
theorem mapped_det_expand (f : K →+* A) (B C D : M4 (K:=K)) (c d : A) :
    SmallDet.det4 (B.map f+c • C.map f+d • D.map f)=
      f (SmallDet.det4 B)+
      CubicReduction.eval (CubicReduction.mapCoeff f (coeff B C D)) c d+
      SmallDet.det4 (c • C.map f+d • D.map f) := by
  simp [coeff,rowDet,CubicReduction.eval,CubicReduction.mapCoeff,SmallDet.det4,
    SmallDet.det3,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem mapped_eval_difference (f : K →+* A) (n q : CubicReduction.Coeff K) (c d : A) :
    CubicReduction.eval (CubicReduction.mapCoeff f (difference n q)) c d=
      CubicReduction.eval (CubicReduction.mapCoeff f n) c d-
        CubicReduction.eval (CubicReduction.mapCoeff f q) c d := by
  simp [difference,CubicReduction.eval,CubicReduction.mapCoeff] <;> ring

/-- Actual chart cubic, with all constant and top terms accounted for,
over an arbitrary commutative ring including the cubic quotient. -/
theorem actual_cubic_map (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (c d : A) :
    CrossPolynomialOperator.cubic ((CrossPolynomialOperator.physicalData b l m).map f) c d=
      CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d := by
  have h0 := constant_balanced b o.graph.physical l m
  have h4 := mapped_top_balanced f o c d
  have hc : SmallDet.det4 (block (chartConstant b l m) 0)=
      SmallDet.det4 (block (chartConstant b l m) 1) := by
    simpa only [balanced,SmallDet.det4_eq] using h0
  have he (g : Fin 2) :
      CrossPolynomialOperator.block
        (CrossPolynomialOperator.H ((CrossPolynomialOperator.physicalData b l m).map f).right d-
          CrossPolynomialOperator.H ((CrossPolynomialOperator.physicalData b l m).map f).left c) g=
        (block (chartConstant b l m) g).map f+
          c • (block (-refU b l) g).map f+d • (block (refU b m) g).map f := by
    ext i j
    simp [CrossPolynomialOperator.H,CrossPolynomialOperator.physicalData,
      CrossPolynomialOperator.physicalRef,CrossPolynomialOperator.Data.map,
      CrossPolynomialOperator.Ref.map,CrossPolynomialOperator.block,
      chartConstant,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.map_apply,Matrix.neg_apply,smul_eq_mul,block] <;> ring
  unfold CrossPolynomialOperator.cubic chartCoeff
  rw [he 0,he 1,mapped_det_expand,mapped_det_expand,hc,h4,mapped_eval_difference]
  ring

theorem actual_difference_det (f : K →+* A) {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    (CrossPolynomialOperator.block (referenceH f b l c) 0-
      CrossPolynomialOperator.block (referenceH f b m d) 0).det=
    (CrossPolynomialOperator.block (referenceH f b l c) 1-
      CrossPolynomialOperator.block (referenceH f b m d) 1).det := by
  have h := actual_cubic_map f o c d
  rw [hz] at h
  change SmallDet.det4 (CrossPolynomialOperator.block
      (referenceH f b m d-referenceH f b l c) 0)-
    SmallDet.det4 (CrossPolynomialOperator.block
      (referenceH f b m d-referenceH f b l c) 1)=0 at h
  have e (g : Fin 2) :
      CrossPolynomialOperator.block (referenceH f b m d-referenceH f b l c) g=
        -(CrossPolynomialOperator.block (referenceH f b l c) g-
          CrossPolynomialOperator.block (referenceH f b m d) g) := by
    ext i j
    simp [CrossPolynomialOperator.block,Matrix.sub_apply,Matrix.neg_apply] <;> ring
  rw [e 0,e 1,SmallDet.det4_eq,SmallDet.det4_eq,Matrix.det_neg,Matrix.det_neg] at h
  norm_num at h
  exact sub_eq_zero.mp h

end Brent.Paper2.Nonlinear.Receiving.MappedActualCubic
