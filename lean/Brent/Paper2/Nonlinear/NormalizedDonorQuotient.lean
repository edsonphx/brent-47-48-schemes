import Brent.Paper2.Nonlinear.ActualDonorCancellation
import Brent.Paper2.Nonlinear.DonorCompatibility

/-! The original affine donor quotient normalized by its original
reference, with the existing donor commutation proofs. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossComplement
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open DonorCompatibility (commute_smul)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def fixedV (b : GraphBase K) (y : K) (h : Fin 2) : M8 (K:=K) :=
  V b y h*inv (D b.physical 1)

theorem fullMix_norm_commute (b : GraphBase K) (u : UnitOpen b.physical)
    (hdelta : DonorAlgebra.delta b.physical≠0)
    (a : M2 (K:=K)) (h : Fin 2) :
    Commute (X b) (fullMix b a h*inv (D b.physical 1)) := by
  have h2 : Commute (X b) (D b.physical 2*inv (D b.physical 1)) := by
    simpa only [X,cache_eq] using DonorAlgebra.physical_commutes b.physical u hdelta 0 2
  have h3 : Commute (X b) (D b.physical 3*inv (D b.physical 1)) := by
    simpa only [X,cache_eq] using DonorAlgebra.physical_commutes b.physical u hdelta 0 3
  fin_cases h <;>
    simp only [fullMix,Matrix.add_mul,Matrix.smul_mul] <;>
    exact (commute_smul _ _ _ h2).add_right (commute_smul _ _ _ h3)

theorem fixedV_commute (b : GraphBase K) (u : UnitOpen b.physical)
    (hdelta : DonorAlgebra.delta b.physical≠0) (y : K) (h : Fin 2) :
    Commute (X b) (fixedV b y h) := by
  have hE : Commute (X b) (E b h*inv (D b.physical 1)) :=
    fullMix_norm_commute b u hdelta _ h
  have hBa : Commute (X b) (Ba b h*inv (D b.physical 1)) :=
    fullMix_norm_commute b u hdelta _ h
  unfold fixedV V
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,mul_assoc]
  exact (((commute_smul _ _ _ hE).add_right hBa).add_right
    (commute_smul _ _ _ hE)).sub_right ((Commute.refl _).mul_right hE)

end
end Brent.Paper2.Nonlinear.Receiving.CrossComplement
