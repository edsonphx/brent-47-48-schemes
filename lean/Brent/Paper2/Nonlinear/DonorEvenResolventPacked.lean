import Brent.Paper2.Nonlinear.DonorEvenResolventFactoring
import Brent.Paper2.Nonlinear.DonorPackedTactic
import Brent.Paper2.Nonlinear.DonorPackedInventory

/-! Replacement candidate for the 25 source-sampling modules. This
module is deliberately not imported by the production resolvent until
a focused kernel receipt exists. Each scalar proof reflects the actual
factored residual, checks its assigned source-coefficient inventory,
and checks the complement. No generated polynomial equality is trusted. -/

namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource SourceAlternating EtaDivisionData EtaPolynomialFactorization
open DonorResolventSourcePolynomial DonorResolventSourceDegree
open DonorDivisionResidueQuotient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem etaDen_at_self (p : Base K) :
    etaDen p =
      p.r*(p.T+1)*j5 p*denominatorPiece10 p+
      p.s*(p.A-p.T)*j12 p*denominatorPiece16 p+
      p.s*p.r^2*(p.A-p.T)*j13 p*denominatorPiece17 p+
      p.s^2*p.r*(p.T+1)*j6 p*denominatorPiece18 p := by
  simpa only [sourceAt_self] using etaDen_source p p.s p.r

theorem packed_entry_00 (p : Base K) : residue p 0 0=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 0)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_01 (p : Base K) : residue p 0 1=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 1)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_02 (p : Base K) : residue p 0 2=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 2)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_03 (p : Base K) : residue p 0 3=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 3)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_10 (p : Base K) : residue p 1 0=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 4)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_11 (p : Base K) : residue p 1 1=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 5)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_12 (p : Base K) : residue p 1 2=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 6)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_13 (p : Base K) : residue p 1 3=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 7)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_20 (p : Base K) : residue p 2 0=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 8)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_21 (p : Base K) : residue p 2 1=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 9)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_22 (p : Base K) : residue p 2 2=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 10)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_23 (p : Base K) : residue p 2 3=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 11)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_30 (p : Base K) : residue p 3 0=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 12)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_31 (p : Base K) : residue p 3 1=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 13)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_32 (p : Base K) : residue p 3 2=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 14)
      [p.A,p.T,p.z,p.w,p.s,p.r]

theorem packed_entry_33 (p : Base K) : residue p 3 3=0 := by
  rw [residue_factored_coefficients,etaDen_at_self]
  simp [reducedScale,cgNum,cgDen,productQuotient,
    jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
    j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
    denominatorPiece17,denominatorPiece18,commonQuadratic,
    DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
    DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
    flipT,G,G0,k,f,W,PhysicalSource.L,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_packed_ring (DonorPackedInventory.slots 15)
      [p.A,p.T,p.z,p.w,p.s,p.r]

/-- This theorem may replace the sampling proof only after the actual
kernel receipt for this complete dependency cone has succeeded. -/
theorem residue_zero_packed (p : Base K) : residue p=0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa only [Matrix.zero_apply] using packed_entry_00 p
  · simpa only [Matrix.zero_apply] using packed_entry_01 p
  · simpa only [Matrix.zero_apply] using packed_entry_02 p
  · simpa only [Matrix.zero_apply] using packed_entry_03 p
  · simpa only [Matrix.zero_apply] using packed_entry_10 p
  · simpa only [Matrix.zero_apply] using packed_entry_11 p
  · simpa only [Matrix.zero_apply] using packed_entry_12 p
  · simpa only [Matrix.zero_apply] using packed_entry_13 p
  · simpa only [Matrix.zero_apply] using packed_entry_20 p
  · simpa only [Matrix.zero_apply] using packed_entry_21 p
  · simpa only [Matrix.zero_apply] using packed_entry_22 p
  · simpa only [Matrix.zero_apply] using packed_entry_23 p
  · simpa only [Matrix.zero_apply] using packed_entry_30 p
  · simpa only [Matrix.zero_apply] using packed_entry_31 p
  · simpa only [Matrix.zero_apply] using packed_entry_32 p
  · simpa only [Matrix.zero_apply] using packed_entry_33 p

#print axioms residue_zero_packed
#print axioms DonorPackedInventory.slot_count
#print axioms DonorPackedInventory.slot_unique

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
