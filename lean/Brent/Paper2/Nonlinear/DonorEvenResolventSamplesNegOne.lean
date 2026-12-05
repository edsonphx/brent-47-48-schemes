import Brent.Paper2.Nonlinear.DonorEvenResolventData
import Brent.Paper2.Archive.DonorSparseIntegerTactic

/-! Exact reduced even donor certificates at a fixed source coordinate.
All four physical graph coordinates remain indeterminates. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource SourceAlternating EtaDivisionData EtaPolynomialFactorization
open DonorResolventSourcePolynomial DonorResolventSourceDegree
open DonorDivisionResidueQuotient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option Elab.async false
-- Diagnostic output must bypass Lean's per-command stderr capture.
set_option stderrAsMessages false

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_BEGIN sample_neg_one_zero")

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_zero (p : Base K) :
    residue (sourceAt p (-1) 0)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [residue,etaDen_source] <;>
    simp [reducedScale,cgNum,cgDen,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_END sample_neg_one_zero")

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_BEGIN sample_neg_one_one")

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_one (p : Base K) :
    residue (sourceAt p (-1) 1)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [residue,etaDen_source] <;>
    simp [reducedScale,cgNum,cgDen,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_END sample_neg_one_one")

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_BEGIN sample_neg_one_neg_one")

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_one (p : Base K) :
    residue (sourceAt p (-1) (-1))=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [residue,etaDen_source] <;>
    simp [reducedScale,cgNum,cgDen,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_END sample_neg_one_neg_one")

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_BEGIN sample_neg_one_two")

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_two (p : Base K) :
    residue (sourceAt p (-1) 2)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [residue,etaDen_source] <;>
    simp [reducedScale,cgNum,cgDen,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_END sample_neg_one_two")

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_BEGIN sample_neg_one_neg_two")

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_neg_one_neg_two (p : Base K) :
    residue (sourceAt p (-1) (-2))=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [residue,etaDen_source] <;>
    simp [reducedScale,cgNum,cgDen,quotient,productQuotient,
      jCoefficient,lCoefficient,l0Coefficient,l1Coefficient,
      j5,j6,j12,j13,denominatorPiece10,denominatorPiece16,
      denominatorPiece17,denominatorPiece18,commonQuadratic,
      DonorPolynomial.P,DonorPolynomial.rowWeight,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      sourceAt,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    donor_sparse_ring [p.A,p.T,p.z,p.w]

run_cmd Lean.Elab.Command.liftIO (IO.eprintln "BRENT_DECL_END sample_neg_one_neg_two")

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
