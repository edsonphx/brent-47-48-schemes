import Brent.Paper2.Nonlinear.DonorGradedAssembly
import Brent.Paper2.Nonlinear.DonorReferenceRegularity
import Brent.Paper2.Residual.CertifiedInverseSingular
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
    P8 b h*J8 b*P8 b k=P8 b k*J8 b*P8 b h :=
  word_full_of_blocks b h k (word_commutes b h k) (word_commutes (flip b) h k)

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

/-- The original normalized donor algebra commutes on the source open
even when its reference is singular. The reference unit is still needed
by identities that recover a matrix from this total inverse. -/
theorem physical_commutes_of_source (b : Base K) (u : UnitOpen b) (h k : Fin 4) :
    Commute (D b h*Receiving.inv (D b 1))
      (D b k*Receiving.inv (D b 1)) := by
  by_cases hd : (D b 1).det=0
  · have hi : Receiving.inv (D b 1)=0 := by
      rw [Receiving.inv,Receiving.cache_eq]
      exact Residual.InverseReplay.certified_eq_zero_of_det_eq_zero _ hd
    show (D b h*Receiving.inv (D b 1))*(D b k*Receiving.inv (D b 1))=
      (D b k*Receiving.inv (D b 1))*(D b h*Receiving.inv (D b 1))
    simp only [hi,mul_zero,zero_mul]
  · exact physical_commutes b u
      (Receiving.ActualDonorUnits.delta_of_reference b u hd) h k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_delta_nonzero : delta PhysicalSource.anchor≠0 := by
  rw [delta,← SmallDet.det4_eq]
  decide +kernel

end Brent.Paper2.Nonlinear.DonorAlgebra
