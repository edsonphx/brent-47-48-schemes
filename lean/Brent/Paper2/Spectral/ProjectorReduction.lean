import Brent.Paper2.Spectral.MatrixPolynomial
import Brent.Paper2.Spectral.Eigenframe

/-! The lifted polynomial projectors reduce to the original ordered
coordinate projectors. Unit normalization is tracked under the
residue homomorphism. -/
namespace Brent.Paper2.Spectral.ProjectorReduction
open Polynomial RootPolynomial

variable {R S I : Type*} [CommRing R] [CommRing S]
  [Fintype I] [DecidableEq I]

theorem map_omitted (f : R →+* S) (roots : I → R) (i : I) :
    (omitted roots i).map f = omitted (fun j => f (roots j)) i := by
  unfold omitted
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp

theorem map_normalized (f : R →+* S) (roots : I → R) (i : I) (d : Rˣ) :
    (normalized roots i d).map f =
      normalized (fun j => f (roots j)) i (Units.map f.toMonoidHom d) := by
  unfold normalized
  rw [Polynomial.map_mul,Polynomial.map_C,map_omitted]
  rfl

theorem denominator_reduces (f : R →+* S) (roots : I → R) (i : I) (d : Rˣ)
    (hd : (d : R)=(omitted roots i).eval (roots i)) :
    (↑(Units.map f.toMonoidHom d) : S) =
      (omitted (fun j => f (roots j)) i).eval (f (roots i)) := by
  change f (d : R)=_
  rw [hd,← Polynomial.eval_map_apply,map_omitted]

theorem reduces_to_ordered (f : R →+* S) (G : Matrix I I R)
    (G₀ : Matrix I I S) (B₀ : (Matrix I I S)ˣ)
    (roots : I → R) (μ : I → S) (i : I) (d : Rˣ)
    (hG : G.map f=G₀) (hroots : ∀ j, f (roots j)=μ j)
    (hd : (d : R)=(omitted roots i).eval (roots i))
    (hdiag : (↑B₀⁻¹ : Matrix I I S)*G₀*(B₀ : Matrix I I S)=Matrix.diagonal μ) :
    (operatorProjector G roots i d).map f=Projectors.projector B₀ i := by
  unfold operatorProjector
  rw [MatrixPolynomial.map_aeval,hG,map_normalized]
  have hfun : (fun j => f (roots j))=μ := funext hroots
  rw [hfun]
  let e := Units.map f.toMonoidHom d
  have he : (e : S)=(omitted μ i).eval (μ i) := by
    have hh := denominator_reduces f roots i d hd
    rwa [hfun,hroots i] at hh
  rw [MatrixPolynomial.aeval_of_diagonalization G₀ B₀ μ hdiag]
  have hh : (fun k => (normalized μ i e).eval (μ k)) =
      fun k => if k=i then 1 else 0 := by
    funext k
    exact normalized_eval μ i k e he
  rw [hh]
  rfl

end Brent.Paper2.Spectral.ProjectorReduction
