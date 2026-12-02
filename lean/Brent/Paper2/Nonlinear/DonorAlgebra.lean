import Brent.Paper2.Nonlinear.DonorPolynomial
import Brent.Paper2.Nonlinear.PhysicalAnchorBinding
import Brent.Paper2.Nonlinear.DonorReferenceAlgebra

/-! Exact descent of the three cleared donor words to the actual
physical eight-by-eight donor algebra. The only hypotheses are
the visible source denominators and nonzero reference determinant.
There is no commutator hypothesis in physical_commutes. -/
namespace Brent.Paper2.Nonlinear.DonorAlgebra

open PhysicalSource DonorPolynomial
open Spectral.CanonicalTargets (adj4 adj4_eq)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem word_full (b : Base K) (h k : Fin 4) :
    P8 b h*J8 b*P8 b k=P8 b k*J8 b*P8 b h := by
  ext i j
  have hp := congrArg (fun A : M4 => A (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
    (word_commutes b h k)
  have hm := congrArg (fun A : M4 => A (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
    (word_commutes (flip b) h k)
  fin_cases h <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [P8,J8,graded,word,next,flip_twice,Matrix.mul_apply,
      Fin.sum_univ_succ,Fin.ofNat] at hp hm ⊢ <;>
    first | exact hp | exact hm | rfl

theorem word_inv (b : Base K) (h k : Fin 4) :
    P8 b h*invP b*P8 b k=P8 b k*invP b*P8 b h := by
  simp only [invP,Matrix.mul_smul,Matrix.smul_mul,word_full]

/-- The actual undeformed four-slice donor algebra is commutative
throughout its explicit regular domain. -/
theorem physical_commutes (b : Base K) (u : UnitOpen b)
    (hδ : delta b≠0) (h k : Fin 4) :
    Commute (D b h*Receiving.inv (D b 1))
      (D b k*Receiving.inv (D b 1)) := by
  show (D b h*Receiving.inv (D b 1))*(D b k*Receiving.inv (D b 1))=
    (D b k*Receiving.inv (D b 1))*(D b h*Receiving.inv (D b 1))
  calc
    _ = (D b h*Receiving.inv (D b 1)*D b k)*Receiving.inv (D b 1) := by
      simp only [Matrix.mul_assoc]
    _ = (D b k*Receiving.inv (D b 1)*D b h)*Receiving.inv (D b 1) := by
      rw [raw_word b u hδ h k,raw_word b u hδ k h,word_inv b h k]
    _ = _ := by simp only [Matrix.mul_assoc]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_delta_nonzero : delta PhysicalSource.anchor≠0 := by
  rw [delta,← SmallDet.det4_eq]
  decide +kernel

end Brent.Paper2.Nonlinear.DonorAlgebra
