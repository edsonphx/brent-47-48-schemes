import Brent.Paper2.Spectral.Marked.Group0
import Brent.Paper2.Spectral.CompleteEigenframe

namespace Brent.Paper2.MarkedSpectral
open Spectral MvPowerSeries

/-- Ordered diagonalization of every formal generator with this
specific archived marked reduction. -/
theorem marked_frame0_lift {σ : Type} [Fintype σ]
    (G : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))
    (hG : G.map constantCoeff=generator0) :
    ∃ (roots : Fin 8 → MvPowerSeries σ Rat)
      (B : (Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))ˣ),
      (∀ i, constantCoeff (roots i)=roots0 i) ∧
      (∀ i j, i≠j → IsUnit (roots i-roots j)) ∧
      (B : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat)).map constantCoeff=B0 ∧
      (↑B⁻¹ : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))*G*
        (B : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))=Matrix.diagonal roots := by
  apply CompleteEigenframe.exists_frame G generator0 eigenUnit0 roots0 hG diagonalize0
  intro i j h
  by_contra hn
  exact roots0_distinct i j hn h

end Brent.Paper2.MarkedSpectral
