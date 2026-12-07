import Brent.Paper2.Spectral.Marked.Group1
import Brent.Paper2.Spectral.CompleteEigenframe

namespace Brent.Paper2.MarkedSpectral
open Spectral MvPowerSeries

/-- Ordered diagonalization of every formal generator with this
specific archived marked reduction. -/
theorem marked_frame1_lift {σ : Type} [Fintype σ]
    (G : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))
    (hG : G.map constantCoeff=generator1) :
    ∃ (roots : Fin 8 → MvPowerSeries σ Rat)
      (B : (Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))ˣ),
      (∀ i, constantCoeff (roots i)=roots1 i) ∧
      (∀ i j, i≠j → IsUnit (roots i-roots j)) ∧
      (B : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)).map constantCoeff=B1 ∧
      (↑B⁻¹ : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))*G*
        (B : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))=Matrix.diagonal roots := by
  apply CompleteEigenframe.exists_frame G generator1 eigenUnit1 roots1 hG diagonalize1
  intro i j h
  by_contra hn
  exact roots1_distinct i j hn h

end Brent.Paper2.MarkedSpectral
