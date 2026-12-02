import Brent.Paper2.Nonlinear.Agent35CrossComplementDonor

/-! Actual reduction to the three terms in archived equation (4).
The exact C195-E scalar identity is isolated as a separate
dependency: no graph-only vanishing or modular lifting is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource ActualDonorCancellation ActualNumerators
open ActualMixedCubic ActualAffineInverse ActualOddInfinity
open ActualCrossReduction ActualCubic CubicBalance
open Agent26CrossBoundary
open PhysicalReference (refR refU refJ0 refJ1 refA refS refB)
open DonorCompatibility (commute_inverse)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem refJ1_as_Uinverse (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hd : (D b.physical 1).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) (hQ : (Q b).det≠0)
    (hx : (shift (X b) x).det≠0) :
    refJ1 b x=refB b x • inv (refU b x) := by
  have h := actual_quadratic b u x hd hc hr hR hL
  have hJ : refU b x*refJ1 b x=refB b x • (1 : M8 (K:=K)) := by
    rw [refJ1,cache_eq,← mul_assoc]
    change refA b x*(refS b x • (1 : M8 (K:=K))-refA b x)=_
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,h]
    abel
  have hu := refU_unit b u hd hQ x hL hx
  calc
    _ = inv (refU b x)*(refU b x*refJ1 b x) := by
      rw [← mul_assoc,inv_left _ hu,one_mul]
    _ = _ := by rw [hJ,Matrix.mul_smul,mul_one]

theorem donor_cubic_zero {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2) :
    CommutatorIdentities.cross (refU b m) (refJ1 b l)
      (oddDonorAxis b l m h)=0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hUL := refU_unit b o.graph.physical hd o.Qunit l o.gramL o.shiftL
  have hJ := refJ1_as_Uinverse b o.graph.physical l hd hc o.r o.refL
    o.gramL o.Qunit o.shiftL
  have hV := (fixedV_commute b o.graph.physical o.donor m h).symm
  let V := fixedV b m h
  have hcm : Commute V (resolventNorm b m) :=
    resolventNorm_commutes b m V o.shiftR hV
  have hcl : Commute V (inv (resolventNorm b l)) :=
    commute_inverse _ _ (resolventNorm_unit b l o.Qunit o.shiftL)
      (resolventNorm_commutes b l V o.shiftL hV)
  have hratio : refU b m*inv (refU b l)=
      resolventNorm b m*inv (resolventNorm b l) := by
    rw [show refU b m=resolventNorm b m*D b.physical 1 from
      (PhysicalReference.resolvent_binding b o.graph.physical hd m o.gramR o.shiftR).symm,
      show refU b l=resolventNorm b l*D b.physical 1 from
      (PhysicalReference.resolvent_binding b o.graph.physical hd l o.gramL o.shiftL).symm,
      inv_mul _ _ (resolventNorm_unit b l o.Qunit o.shiftL) hd]
    calc
      _ = resolventNorm b m*(D b.physical 1*inv (D b.physical 1))*
        inv (resolventNorm b l) := by noncomm_ring
      _ = _ := by rw [inv_right _ hd,mul_one]
  have hcomm : Commute V (refU b m*inv (refU b l)) := by
    rw [hratio]
    exact hcm.mul_right hcl
  have hh : refU b m*inv (refU b l)*V*refU b l=V*refU b m := by
    rw [← hcomm.eq]
    calc
      _ = V*refU b m*(inv (refU b l)*refU b l) := by noncomm_ring
      _ = _ := by rw [inv_left _ hUL,mul_one]
  rw [oddDonorAxis_binding o h,hJ]
  unfold CommutatorIdentities.cross
  change refU b m*(refB b l • inv (refU b l))*
      ((m-l)⁻¹ • (V*refU b l))-
    ((m-l)⁻¹ • (V*refU b l))*(refB b l • inv (refU b l))*refU b m=0
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [show refU b m*inv (refU b l)*(V*refU b l)=V*refU b m by
    rw [← mul_assoc]; exact hh,
    show V*refU b l*inv (refU b l)*refU b m=V*refU b m by
      rw [mul_assoc V,inv_right _ hUL,mul_one],
    mul_comm (refB b l),sub_self]

theorem cubic_axis_scalar {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) :
    axisCubic b v l m h=
      mixLeft (EtaArchive.actualSource b) l m 0 •
      CommutatorIdentities.cross (refU b m) (refJ1 b l)
        (R b.physical (oddIndex h)) := by
  unfold axisCubic
  rw [axisT_split o h href he]
  have hh := donor_cubic_zero o h
  unfold CommutatorIdentities.cross at hh ⊢
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,← smul_sub]
  rw [show _ + _ - (_ + _) =
    mixLeft (EtaArchive.actualSource b) l m 0 •
      (refU b m*refJ1 b l*R b.physical (oddIndex h)-
       R b.physical (oddIndex h)*refJ1 b l*refU b m)+
    (refU b m*refJ1 b l*oddDonorAxis b l m h-
      oddDonorAxis b l m h*refJ1 b l*refU b m) by
      rw [smul_sub]; abel,hh,add_zero]

/-- C195-E equation (4) reduces the cubic multiplier to this
scalar. The hypothesis hC195E is the separate exact determinant
coefficient identity, NOT the desired cross closure. -/
theorem actual_subtraction_scalar {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (hB : refB b m≠0)
    (hC195E : (chartCoeff b l m).cdd=refB b m*(chartCoeff b l m).c) :
    ((chartCoeff b l m).c/(chartCoeff b l m).ccd)*
      mixLeft (EtaArchive.actualSource b) l m 0 =
      mixRight (EtaArchive.actualSource b) l m 0/refB b m := by
  have hh := (cubic_coeffs o).2.2
  rw [hC195E] at hh
  field_simp [hq,hB]
  linear_combination -hh

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
