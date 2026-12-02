import Brent.Paper2.Nonlinear.Agent38ComplementBindingScalar

/-! Equation (4) in the actual fixed gauge, with the two parity
blocks kept separate. No interpolation or modular vanishing. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualMixedCubic ActualAffineInverse ActualDonorCancellation ActualCrossReduction ActualNumerators
open PhysicalReference (refR refU refJ0 refJ1 refB)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

private theorem at_add (A B : M8 (K:=K)) (g k : Fin 2) :
    blockAt (A+B) g k=blockAt A g k+blockAt B g k := rfl
private theorem at_sub (A B : M8 (K:=K)) (g k : Fin 2) :
    blockAt (A-B) g k=blockAt A g k-blockAt B g k := rfl
private theorem at_smul (a : K) (A : M8 (K:=K)) (g k : Fin 2) :
    blockAt (a • A) g k=a • blockAt A g k := rfl

theorem cross_block (H J N : M8 (K:=K))
    (hH : even H) (hJ : even J) (g k : Fin 2) :
    blockAt (CommutatorIdentities.cross H J N) g k =
      block H g*block J g*blockAt N g k-
        blockAt N g k*block J k*block H k := by
  unfold CommutatorIdentities.cross
  rw [at_sub,blockAt_left_even _ _ (even_mul hH hJ),
    block_mul _ _ hH,blockAt_right_even _ _ hH,blockAt_right_even _ _ hJ]

theorem omega_cross_block (O H J N : M8 (K:=K))
    (hO : even O) (hH : even H) (hJ : even J) (g k : Fin 2) :
    blockAt (O*CommutatorIdentities.cross H J N) g k =
      block O g*(block H g*block J g*blockAt N g k-
        blockAt N g k*block J k*block H k) := by
  rw [blockAt_left_even _ _ hO,cross_block _ _ _ hH hJ]

private theorem first_block_cancel
    (O Oi B Br Zi Zir A Ar Oir Y : M4 (K:=K)) (s : K)
    (hO : O*Oi=1) :
    O*((Oi*B.transpose)*(s • (Zi*A))*(Oi*Y)-
      (Oi*Y)*(s • (Zir*Ar))*(Oir*Br.transpose)) =
      s • (B.transpose*Zi*A*Oi*Y-Y*Zir*Ar*Oir*Br.transpose) := by
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  congr 1
  calc
    _ = (O*Oi)*B.transpose*Zi*A*Oi*Y-(O*Oi)*Y*Zir*Ar*Oir*Br.transpose := by noncomm_ring
    _ = _ := by rw [hO]; simp

private theorem donor_block_cancel
    (O Oi Or Oir A Ar B Br V Zr : M4 (K:=K)) (s : K)
    (hO : O*Oi=1) (hOr : Or*Oir=1) :
    O*((Oi*B.transpose)*(A.transpose*O)*(s • (V*Ar*Zr))-
      (s • (V*Ar*Zr))*(Ar.transpose*Or)*(Oir*Br.transpose)) =
      s • (B.transpose*A.transpose*O*V*Ar*Zr-
        O*V*Ar*Zr*Ar.transpose*Br.transpose) := by
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  congr 1
  calc
    _ = (O*Oi)*B.transpose*A.transpose*O*V*Ar*Zr-
      O*V*Ar*Zr*Ar.transpose*(Or*Oir)*Br.transpose := by noncomm_ring
    _ = _ := by rw [hO,hOr]; simp

private theorem subtraction_block_cancel
    (O Oi B Br Z Zi Zr Zir A Ar Y : M4 (K:=K)) (s : K)
    (hO : O*Oi=1) :
    O*((B*Z)*(s • (Zi*A))*(Oi*Y)-
      (Oi*Y)*(s • (Zir*Ar))*(Br*Zr)) =
      s • (O*B*Z*Zi*A*Oi*Y-Y*Zir*Ar*Br*Zr) := by
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  congr 1
  calc
    _ = O*B*Z*Zi*A*Oi*Y-(O*Oi)*Y*Zir*Ar*Br*Zr := by noncomm_ring
    _ = _ := by rw [hO]; simp

/-- All matrix factors are the actual physical factors. The one
remaining scalar coefficient identity is C195-E. -/
theorem actual_gauged_axis {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hC195E : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c) :
    blockAt (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k =
      gaugedLinear (actualAxisData b h g k) l m (refB b l)
        (mixRight (EtaArchive.actualSource b) l m 0/refB b m) := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hG := fixedGauge_unit b hR hO
  have hK := fixedK_unit b hd o.Qunit hR hO
  have href : (ActualDonorDivision.Lrow b 1).det≠0 := by
    rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hR hO
  have hb := actual_refB_unit b o.graph.physical hd hc o.r o.Qunit hR hO m o.refR o.gramR
  have hAe := shift_even b hd l
  have hBe := shift_even b hd m
  have hAie := even_inv hAe o.shiftL
  have hBie := even_inv hBe o.shiftR
  have hOe := omega_even b.physical
  have hOie := even_inv hOe hO
  have hKe := fixedK_even b hd hR hO
  have hKie := even_inv hKe hK
  have hRfix := refR_fixed_gauge b o.graph.physical hd hR hO m
  have hUfix := refU_fixed_gauge b o.graph.physical hd m o.gramR o.shiftR
  have hJ0fix := refJ0_fixed_gauge b o.graph.physical hd hR hO l o.refL o.shiftL
  have hJ1fix := refJ1_fixed_gauge b o.graph.physical hd hc o.r hR hO o.Qunit
    l o.refL o.gramL o.shiftL
  have hNfix := receiver_fixed_gauge b o.graph.physical hd hR hO (oddIndex h)
  have hTfix := oddDonorAxis_fixed_gauge o h
  have hEq := congrArg (fun M : M8 (K:=K) => M*fixedGauge b)
    (actual_axis_equation4 o h hR hO href he hq hb hC195E)
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
    cross_fixed_right _ _ _ _ hG,hRfix,hUfix,hJ0fix,hJ1fix,hNfix,hTfix] at hEq
  have hBlock := congrArg (fun M : M8 (K:=K) => blockAt (Om b.physical*M) g k) hEq
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,at_add,at_sub,at_smul] at hBlock
  conv at hBlock =>
    rhs
    simp (disch := solve_by_elim [even_mul,even_transpose,even_smul]) only
      [omega_cross_block,cross_block,block_mul,block_smul,block_transpose,
        blockAt_left_even,blockAt_right_even,at_smul]
    simp only [← block_inv _ hAe o.shiftL,← block_inv _ hBe o.shiftR,
      ← block_inv _ hOe hO,← block_inv _ hKe hK,
      shifted_block,← actual_mixV b h g k m]
  let d := actualAxisData b h g k
  have hO4 : d.O*d.Oi=1 := inv_right _ (block_det_ne _ hOe hO g)
  have hOr4 : d.Or*d.Oir=1 := inv_right _ (block_det_ne _ hOe hO k)
  change blockAt (Om b.physical*(leftMatrix b v l m h 0*fixedGauge b)) g k =
    d.O*((d.Oi*(shifted d m).transpose)*(refB b l • (d.Zi*shifted d l))*(d.Oi*d.Y)-
      (d.Oi*d.Y)*(refB b l • (d.Zir*shiftedR d l))*(d.Oir*(shiftedR d m).transpose))+
    d.O*((d.Oi*(shifted d m).transpose)*((inv (shifted d l)).transpose*d.O)*
        ((m-l)⁻¹ • (mixV d m*inv (shiftedR d l)*d.Zr))-
      ((m-l)⁻¹ • (mixV d m*inv (shiftedR d l)*d.Zr))*
        ((inv (shiftedR d l)).transpose*d.Or)*(d.Oir*(shiftedR d m).transpose))-
    (mixRight (EtaArchive.actualSource b) l m 0/refB b m) •
      (d.O*((inv (shifted d m)*d.Z)*(refB b l • (d.Zi*shifted d l))*(d.Oi*d.Y)-
        (d.Oi*d.Y)*(refB b l • (d.Zir*shiftedR d l))*(inv (shiftedR d m)*d.Zr))) at hBlock
  rw [hBlock,first_block_cancel _ _ _ _ _ _ _ _ _ _ _ hO4,
    donor_block_cancel _ _ _ _ _ _ _ _ _ _ _ hO4 hOr4,
    subtraction_block_cancel _ _ _ _ _ _ _ _ _ _ _ _ hO4,smul_smul] <;> rfl

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
