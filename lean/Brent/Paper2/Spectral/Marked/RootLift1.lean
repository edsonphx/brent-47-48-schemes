import Brent.Paper2.Spectral.Marked.Group1
import Brent.Paper2.Spectral.CharpolyLift

/-! All-orders characteristic roots for the concrete marked group 1.
Only the reduction of the moving generator to the archived generator
is a hypothesis. The roots, their unit differences and annihilation
are conclusions of the formal-series construction. -/
namespace Brent.Paper2.MarkedSpectral
open Spectral MvPowerSeries

theorem marked_roots1_lift {σ : Type} [Fintype σ]
    (G : Matrix (Fin 8) (Fin 8) (MvPowerSeries σ Rat))
    (hG : G.map constantCoeff=generator1) :
    ∃ λ : Fin 8 → MvPowerSeries σ Rat,
      (∀ i, constantCoeff (λ i)=roots1 i) ∧
      (∀ i j, i≠j → IsUnit (λ i-λ j)) ∧
      G.charpoly=RootPolynomial.split λ ∧
      Polynomial.aeval G (RootPolynomial.split λ)=0 := by
  apply CharpolyLift.lift_charpoly G generator1 eigenUnit1 roots1 hG diagonalize1
  intro i j h
  by_contra hn
  exact roots1_distinct i j hn h

end Brent.Paper2.MarkedSpectral
