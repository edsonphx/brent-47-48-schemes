import Brent.Paper2.Spectral.OrderedRootLift
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Apply ordered simple-root lifting to the actual characteristic
polynomial of a matrix over a formal-series ring. Cayley-Hamilton
discharges the annihilation hypothesis in RootPolynomial. -/
namespace Brent.Paper2.Spectral.CharpolyLift
open MvPowerSeries Polynomial RootPolynomial AdicNewton

variable {σ k I : Type} [Field k] [Fintype σ]
  [Fintype I] [DecidableEq I]

theorem marked_charpoly (G : Matrix I I k) (B : (Matrix I I k)ˣ)
    (μ : I → k)
    (h : (↑B⁻¹ : Matrix I I k)*G*(B : Matrix I I k)=Matrix.diagonal μ) :
    G.charpoly=split μ := by
  calc
    G.charpoly = ((↑B⁻¹ : Matrix I I k)*G*(B : Matrix I I k)).charpoly :=
      (Matrix.charpoly_units_conj' B G).symm
    _ = (Matrix.diagonal μ).charpoly := by rw [h]
    _ = split μ := Matrix.charpoly_diagonal μ

theorem lift_charpoly (G : Matrix I I (Series σ k)) (G₀ : Matrix I I k)
    (B₀ : (Matrix I I k)ˣ) (μ : I → k)
    (hred : G.map constantCoeff=G₀)
    (hdiag : (↑B₀⁻¹ : Matrix I I k)*G₀*(B₀ : Matrix I I k)=Matrix.diagonal μ)
    (hμ : Function.Injective μ) :
    ∃ λ : I → Series σ k,
      (∀ i, constantCoeff (λ i)=μ i) ∧
      (∀ i j, i≠j → IsUnit (λ i-λ j)) ∧
      G.charpoly=split λ ∧ Polynomial.aeval G (split λ)=0 := by
  have hm : G.charpoly.map constantCoeff=split μ := by
    rw [← Matrix.charpoly_map,hred]
    exact marked_charpoly G₀ B₀ μ hdiag
  obtain ⟨λ,hλ,hsep,hs⟩ := OrderedRootLift.lift_ordered G.charpoly μ hμ
    hm G.charpoly_monic G.charpoly_natDegree_eq_dim
  refine ⟨λ,hλ,hsep,hs,?_⟩
  rw [← hs]
  exact Matrix.aeval_self_charpoly G

end Brent.Paper2.Spectral.CharpolyLift
