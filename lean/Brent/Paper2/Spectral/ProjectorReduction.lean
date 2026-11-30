import Brent.Paper2.Spectral.MatrixPolynomial
import Brent.Paper2.Spectral.Eigenframe

/-! The lifted polynomial projectors reduce to the original ordered
coordinate projectors. Unit normalization is tracked under the
residue homomorphism. -/
namespace Brent.Paper2.Spectral.ProjectorReduction
open Polynomial RootPolynomial

variable {R S I : Type*} [CommRing R] [CommRing S]
  [Fintype I] [DecidableEq I]

theorem map_omitted (f : R →+* S) (λ : I → R) (i : I) :
    (omitted λ i).map f = omitted (fun j => f (λ j)) i := by
  unfold omitted
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

theorem map_normalized (f : R →+* S) (λ : I → R) (i : I) (d : Rˣ) :
    (normalized λ i d).map f =
      normalized (fun j => f (λ j)) i (Units.map f.toMonoidHom d) := by
  unfold normalized
  rw [Polynomial.map_mul,Polynomial.map_C,map_omitted]
  rfl

theorem denominator_reduces (f : R →+* S) (λ : I → R) (i : I) (d : Rˣ)
    (hd : (d : R)=(omitted λ i).eval (λ i)) :
    (↑(Units.map f.toMonoidHom d) : S) =
      (omitted (fun j => f (λ j)) i).eval (f (λ i)) := by
  change f (d : R)=_
  rw [hd,← Polynomial.eval_map_apply,map_omitted]

theorem reduces_to_ordered (f : R →+* S) (G : Matrix I I R)
    (G₀ : Matrix I I S) (B₀ : (Matrix I I S)ˣ)
    (λ : I → R) (μ : I → S) (i : I) (d : Rˣ)
    (hG : G.map f=G₀) (hλ : ∀ j, f (λ j)=μ j)
    (hd : (d : R)=(omitted λ i).eval (λ i))
    (hdiag : (↑B₀⁻¹ : Matrix I I S)*G₀*(B₀ : Matrix I I S)=Matrix.diagonal μ) :
    (operatorProjector G λ i d).map f=Projectors.projector B₀ i := by
  unfold operatorProjector
  rw [MatrixPolynomial.map_aeval,hG,map_normalized]
  have hfun : (fun j => f (λ j))=μ := funext hλ
  rw [hfun]
  let e := Units.map f.toMonoidHom d
  have he : (e : S)=(omitted μ i).eval (μ i) := by
    have hh := denominator_reduces f λ i d hd
    rwa [hfun,hλ i] at hh
  rw [MatrixPolynomial.aeval_of_diagonalization G₀ B₀ μ hdiag]
  have hh : (fun k => (normalized μ i e).eval (μ k)) =
      fun k => if k=i then 1 else 0 := by
    funext k
    exact normalized_eval μ i k e he
  rw [hh]
  rfl

end Brent.Paper2.Spectral.ProjectorReduction
