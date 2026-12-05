import Brent.Paper2.Nonlinear.DonorEvenResolventFactoring
import Brent.Paper2.Nonlinear.DonorPackedBatchTactic
import Brent.Paper2.Nonlinear.DonorPackedInventory

/-! Controlled Lean A/B elaboration benchmark. Same pinned toolchain,
imports, scalar goals, source slots, options and runner. Both commands
perform actual decide +kernel checks. The global proof is timed first;
no ratio is valid unless both commands and their axiom audit succeed. -/

namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource SourceAlternating EtaDivisionData EtaPolynomialFactorization
open DonorResolventSourcePolynomial DonorResolventSourceDegree
open DonorDivisionResidueQuotient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem etaDen_global_at_self (p : Base K) :
    etaDen p =
      p.r*(p.T+1)*j5 p*denominatorPiece10 p+
      p.s*(p.A-p.T)*j12 p*denominatorPiece16 p+
      p.s*p.r^2*(p.A-p.T)*j13 p*denominatorPiece17 p+
      p.s^2*p.r*(p.T+1)*j6 p*denominatorPiece18 p := by
  simpa only [sourceAt_self] using etaDen_source p p.s p.r

#time theorem benchmark_global_dag (p : Base K) : residue p = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [residue_factored_coefficients,etaDen_global_at_self]
    simp [reducedScale,cgNum,cgDen,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,Matrix.zero_apply,smul_eq_mul,Fin.sum_univ_succ]
  donor_packed_batch [p.A,p.T,p.z,p.w,p.s,p.r]


#time theorem benchmark_local_cache (p : Base K) : residue p = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    rw [residue_factored_coefficients,etaDen_global_at_self]
    simp [reducedScale,cgNum,cgDen,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,Matrix.zero_apply,smul_eq_mul,Fin.sum_univ_succ]
  · donor_packed_ring (DonorPackedInventory.slots 0) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 1) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 2) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 3) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 4) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 5) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 6) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 7) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 8) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 9) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 10) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 11) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 12) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 13) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 14) [p.A,p.T,p.z,p.w,p.s,p.r]
  · donor_packed_ring (DonorPackedInventory.slots 15) [p.A,p.T,p.z,p.w,p.s,p.r]


end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent

#print axioms Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent.benchmark_global_dag
#print axioms Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent.benchmark_local_cache
