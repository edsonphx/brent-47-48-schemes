import Brent.Paper2.Spectral.Marked.Group0
import Brent.Paper2.Spectral.CharpolyLift

/-! All-orders characteristic roots for the concrete marked group 0.
Only the reduction of the moving generator to the archived generator
is a hypothesis. The roots, their unit differences and annihilation
are conclusions of the formal-series construction. -/
namespace Brent.Paper2.MarkedSpectral
open Spectral MvPowerSeries

theorem marked_roots0_lift {σ : Type} [Fintype σ]
    (G : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))
    (hG : G.map constantCoeff=generator0) :
    ∃ roots : Fin 8 → MvPowerSeries σ Rat,
      (∀ i, constantCoeff (roots i)=roots0 i) ∧
      (∀ i j, i≠j → IsUnit (roots i-roots j)) ∧
      G.charpoly=RootPolynomial.split roots ∧
      Polynomial.aeval G (RootPolynomial.split roots)=0 := by
  apply CharpolyLift.lift_charpoly G generator0 eigenUnit0 roots0 hG diagonalize0
  intro i j h
  by_contra hn
  exact roots0_distinct i j hn h

end Brent.Paper2.MarkedSpectral
