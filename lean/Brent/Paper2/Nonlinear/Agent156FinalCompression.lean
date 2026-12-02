import Brent.Paper2.Nonlinear.Agent111FinalIntegration
import Brent.Paper2.Nonlinear.Agent152QuadraticRemainder
import Brent.Paper2.Nonlinear.Agent133DirectMarkedRawColumns

/-! Agent 120. Exact coefficient support for the FIRST marked cross,
using the actual affine pencil and the fixed marked gauge. The second
cross support is supplied by Agent152. These are polynomial zeros
before evaluating at the marked root, not modular vanishing tests.

Also certify the trace-moment constraints directly in the polynomial
ring, before reducing by the receiving cubic. They can be removed
from a coefficient replay without reconstructing a marked trajectory.
The parity-allowed individual entries remain to be certified. -/
namespace Brent.Paper2.Nonlinear.Agent156FinalCompression
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualInput)
open RelativeSpectralCoordinates (Graded graded_mul graded_sub graded_smul)
open RelativeActualPair (grade_add donor_grade receiver_grade)
open ActualReceiverRemainder (M PM left iRef scalar)
open Agent138MarkedDivisibility.Quadratic (A B affine_eval)
open Agent152QuadraticRemainder (evenS_grade inverse_left_grade
  inverse_reference_grade A2_grade B2_grade)
noncomputable section

local notation "g" => movingBase
local notation "u" => actualInput.u
local notation "a" => actualInput.a

theorem even_constant_grade : Graded 0 (A 0) := by
  have h : Graded 0 (ReceiverAffine.A g u a 0) := by
    change Graded 0
      (ReceiverAffine.evenS g u a * PhysicalSource.R g.physical 0 +
        Receiving.Q g * (a • PhysicalSource.D g.physical 0 +
          ReceiverAffine.t0 g u a • PhysicalSource.D g.physical 1))
    exact grade_add
      (graded_mul evenS_grade (receiver_grade g.physical 0))
      (graded_mul RelativeActualPair.Q_grade
        (grade_add (graded_smul (donor_grade g.physical 0) _)
          (graded_smul (donor_grade g.physical 1) _)))
  exact graded_mul (graded_mul inverse_left_grade h) inverse_reference_grade

theorem even_linear_grade : Graded 0 (B 0) := by
  have h : Graded 0 (ReceiverAffine.C g u a 0) := by
    change Graded 0
      (Receiving.Q g * (ReceiverAffine.t1 g u • PhysicalSource.D g.physical 1))
    exact graded_mul RelativeActualPair.Q_grade
      (graded_smul (donor_grade g.physical 1) _)
  exact graded_mul (graded_mul inverse_left_grade h) inverse_reference_grade

def first0 : M := A 2 * A 0 - A 0 * A 2
def first1 : M := A 2 * B 0 + B 2 * A 0 - (A 0 * B 2 + B 0 * A 2)
def first2 : M := B 2 * B 0 - B 0 * B 2

theorem first0_grade : Graded 1 first0 :=
  graded_sub (graded_mul A2_grade even_constant_grade)
    (graded_mul even_constant_grade A2_grade)

theorem first1_grade : Graded 1 first1 :=
  graded_sub
    (grade_add (graded_mul A2_grade even_linear_grade)
      (graded_mul B2_grade even_constant_grade))
    (grade_add (graded_mul even_constant_grade B2_grade)
      (graded_mul even_linear_grade A2_grade))

theorem first2_grade : Graded 1 first2 :=
  graded_sub (graded_mul B2_grade even_linear_grade)
    (graded_mul even_linear_grade B2_grade)

/-- Ninety-six actual scalar coefficients of the first cross vanish
without using either marked commutator or the receiving cubic. -/
theorem first_even_coefficients (i j : Fin 8)
    (h : (i.val / 4 + j.val / 4) % 2 = 0) :
    first0 i j = 0 ∧ first1 i j = 0 ∧ first2 i j = 0 := by
  have hn : (i.val / 4 + j.val / 4) % 2 ≠ 1 := by omega
  exact ⟨first0_grade i j hn, first1_grade i j hn, first2_grade i j hn⟩

def firstPolynomial (i j : Fin 8) : Polynomial K :=
  Polynomial.C (first0 i j) + Polynomial.C (first1 i j) * Polynomial.X +
    Polynomial.C (first2 i j) * Polynomial.X^2

theorem first_even_polynomial (i j : Fin 8)
    (h : (i.val / 4 + j.val / 4) % 2 = 0) :
    firstPolynomial i j = 0 := by
  obtain ⟨h0,h1,h2⟩ := first_even_coefficients i j h
  simp [firstPolynomial,h0,h1,h2]

/-- Explicit exact binding to the original first marked commutator. -/
theorem first_remainder_exact :
    first0 + actualInput.b • first1 + actualInput.b^2 • first2 =
      (scalar 2 * scalar 0) • Agent76FinalClosure.defect 0 := by
  calc
    _ = (A 2 + actualInput.b • B 2) * (A 0 + actualInput.b • B 0) -
        (A 0 + actualInput.b • B 0) * (A 2 + actualInput.b • B 2) := by
      simp only [first0,first1,first2,Matrix.add_mul,Matrix.mul_add,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,smul_sub,pow_two]
      abel
    _ = _ := by
      rw [affine_eval,affine_eval]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      rw [mul_comm (scalar 0) (scalar 2),← smul_sub]
      rfl

/-- No cubic quotient or marked evaluation is needed for these
physical zero remainders. -/
theorem first_even_remainder (i j : Fin 8)
    (h : (i.val / 4 + j.val / 4) % 2 = 0) :
    first0 i j + actualInput.b * first1 i j + actualInput.b^2 * first2 i j = 0 := by
  obtain ⟨h0,h1,h2⟩ := first_even_coefficients i j h
  simp [h0,h1,h2]

section PolynomialMoments
open ActualReceiverAffine (N)
open ActualReceiverBlockCertificate (blockAdj blockNumerator)

def cofactor : PM := blockAdj (N 1)
def weightedGenerator : PM := N 2 * cofactor
def weightedSlice (i : Fin 4) : PM := N i * cofactor

/-- An exact identity in K[X], not merely an identity at one root. -/
theorem weighted_raw_commutator (i : Fin 4) :
    blockNumerator 2 i * cofactor =
      weightedGenerator * weightedSlice i - weightedSlice i * weightedGenerator := by
  unfold blockNumerator weightedGenerator weightedSlice cofactor
  noncomm_ring

/-- Every moment is identically zero as a polynomial. In particular
its coefficients need not be included in a rational certificate. -/
theorem raw_moment_zero (i : Fin 4) (n : Nat) :
    Matrix.trace (weightedGenerator^n * (blockNumerator 2 i * cofactor)) = 0 := by
  rw [weighted_raw_commutator]
  exact Agent105MarkedDefectClosure.trace_moment weightedGenerator (weightedSlice i) n

theorem raw_moment_coefficient_zero (i : Fin 4) (n k : Nat) :
    (Matrix.trace (weightedGenerator^n * (blockNumerator 2 i * cofactor))).coeff k = 0 := by
  rw [raw_moment_zero,Polynomial.coeff_zero]

end PolynomialMoments
end
end Brent.Paper2.Nonlinear.Agent156FinalCompression
