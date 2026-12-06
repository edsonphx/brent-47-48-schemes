import Brent.Paper2.Nonlinear.DonorGraphCofactors
import Brent.Paper2.Archive.SparseExpressionTactic
import Mathlib.Data.Finset.NatAntidiagonal

namespace Brent.Paper2.Nonlinear.DonorGraphPolynomial
open PhysicalSource
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option stderrAsMessages false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem coeff_mul_two {R : Type*} [Semiring R]
    (p q : Polynomial R) :
    (p*q).coeff 2 = p.coeff 0 * q.coeff 2 +
      p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  simp [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ]

private theorem coeff_mul_three {R : Type*} [Semiring R]
    (p q : Polynomial R) :
    (p*q).coeff 3 = p.coeff 0 * q.coeff 3 +
      p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 +
      p.coeff 3 * q.coeff 0 := by
  simp [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ]

private theorem coeff_mul_four {R : Type*} [Semiring R]
    (p q : Polynomial R) :
    (p*q).coeff 4 = p.coeff 0 * q.coeff 4 +
      p.coeff 1 * q.coeff 3 +
      p.coeff 2 * q.coeff 2 +
      p.coeff 3 * q.coeff 1 +
      p.coeff 4 * q.coeff 0 := by
  simp [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ]

private theorem coeff_mul_five {R : Type*} [Semiring R]
    (p q : Polynomial R) :
    (p*q).coeff 5 = p.coeff 0 * q.coeff 5 +
      p.coeff 1 * q.coeff 4 +
      p.coeff 2 * q.coeff 3 +
      p.coeff 3 * q.coeff 2 +
      p.coeff 4 * q.coeff 1 +
      p.coeff 5 * q.coeff 0 := by
  simp [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ]

private theorem coeff_mul_six {R : Type*} [Semiring R]
    (p q : Polynomial R) :
    (p*q).coeff 6 = p.coeff 0 * q.coeff 6 +
      p.coeff 1 * q.coeff 5 +
      p.coeff 2 * q.coeff 4 +
      p.coeff 3 * q.coeff 3 +
      p.coeff 4 * q.coeff 2 +
      p.coeff 5 * q.coeff 1 +
      p.coeff 6 * q.coeff 0 := by
  simp [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ]

/-- A nontrivial interior graph coefficient of the original mixed donor word.
The graph coefficient is extracted before expanding the source parameters. -/
theorem word02_sparse_coefficient_1_2_2_6 (b : Base K) :
    coefficient (word b 0 2 1 2) 2 6 =
      coefficient (word b 2 0 1 2) 2 6 := by
  classical
  run_tac IO.eprintln "Expanding the original matrix word"
  simp only [word,compact_reference_adjugate,Matrix.mul_apply,Fin.sum_univ_succ]
  run_tac IO.eprintln "Extracting the two graph coefficients"
  simp (config := { maxSteps := 1000000 }) [coefficient,matrix,
    compactReferenceCofactors,compactDiagonalCofactor,compactOffDiagonalCofactor,
    WeightedDiagonalAdjugate.otherPair,sourceCofactor,
    DonorReferenceCofactors.rightKernel,DonorReferenceCofactors.leftKernel,
    rowWeights,diagonalGraph,graphG,graphG0,graphF,graphW,graphL,
    constant,zVar,wVar,nextBase,Fin.succAbove,Fin.castSucc,Fin.succ,
    Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_one,
    Polynomial.mul_coeff_one,coeff_mul_two,coeff_mul_three,coeff_mul_four,
    coeff_mul_five,coeff_mul_six,pow_succ]
  run_tac IO.eprintln "Graph coefficients extracted; reflecting the scalar equality"
  all_goals sparse_ring [b.A,b.T,b.s,b.r]

end
end Brent.Paper2.Nonlinear.DonorGraphPolynomial
