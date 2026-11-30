import Brent.Paper2.Closure
import Brent.Paper2.GraphAlgebra
import Mathlib

/-! Assemble spectral equations and transfer the resulting residual
vanishing back to the physical ring. All assumptions here are explicit
ring identities, not numerical ranks at a point. -/
namespace Brent.Paper2.RelativeClosure
open scoped BigOperators

section Stack
variable {R : Type*} [CommRing R] [IsDomain R]

/-- The residuals vanish on a scheme-theoretic divisor, and therefore
admit a common regular-parameter factor. -/
theorem factor_residuals {r : Nat} (h : R) (g : Fin r → R)
    (hz : ∀ i, Ideal.Quotient.mk (Ideal.span {h}) (g i) = 0) :
    ∃ e : Fin r → R, ∀ i, g i = h*e i := by
  classical
  choose e he using fun i => Closure.exists_divided_residual h (g i) (hz i)
  exact ⟨e,he⟩

/-- A uniform row of the stacked coefficient matrix.
In the Paper 2 application n=9, m=64, r=84 and s=46. -/
def stack {n m r s : Nat}
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (L : Fin n → Matrix (Fin m) (Fin s) R)
    (sel : Fin n → Fin s → Fin m) :
    Matrix (Fin n × Fin m) (Fin r) R :=
  fun ij k => (H ij.1-L ij.1*(H ij.1).submatrix (sel ij.1) id) ij.2 k

theorem stack_eq_zero {n m r s : Nat}
    (h : R) (hh : h≠0) (e : Fin r → R)
    (f : Fin n → Fin m → R)
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (L : Fin n → Matrix (Fin m) (Fin s) R)
    (sel : Fin n → Fin s → Fin m)
    (hform : ∀ a i, f a i=h*(H a).mulVec e i)
    (hmem : ∀ a i, f a i=(L a).mulVec (fun j => f a (sel a j)) i) :
    (stack H L sel).mulVec e=0 := by
  funext ij
  have hz := Closure.divided_membership h hh (f ij.1) e
    (H ij.1) (L ij.1) (sel ij.1) (hform ij.1) (hmem ij.1)
  simpa [stack,Matrix.mulVec,dotProduct] using congrFun hz ij.2

/-- A single invertible minor of the stacked spectral equations is
enough. The selected rows may come from different reference groups. -/
theorem close_stack {n m r s : Nat}
    (h : R) (hh : h≠0) (g e : Fin r → R)
    (f : Fin n → Fin m → R)
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (L : Fin n → Matrix (Fin m) (Fin s) R)
    (sel : Fin n → Fin s → Fin m) (rows : Fin r → Fin n × Fin m)
    (hg : ∀ i, g i=h*e i)
    (hform : ∀ a i, f a i=h*(H a).mulVec e i)
    (hmem : ∀ a i, f a i=(L a).mulVec (fun j => f a (sel a j)) i)
    (hu : IsUnit ((stack H L sel).submatrix rows id).det) :
    e=0 ∧ g=0 := by
  have hz := stack_eq_zero h hh e f H L sel hform hmem
  have hs : ((stack H L sel).submatrix rows id).mulVec e=0 := by
    funext i
    simpa [Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using congrFun hz (rows i)
  have he := Closure.mulVec_zero_of_unit_det _ hu _ hs
  refine ⟨he,?_⟩
  funext i
  simp [hg,he]

end Stack

section Descent
variable {R S : Type*} [CommRing R] [CommRing S]

/-- An injective extension, such as the completion of the Noetherian
local domain in the application, cannot create vanishing of a physical
residual. The injectivity itself is a required geometric lemma. -/
theorem residuals_descend {r : Nat} (φ : R →+* S)
    (hinj : Function.Injective φ) (g : Fin r → R)
    (hz : ∀ i, φ (g i)=0) : g=0 := by
  funext i
  apply hinj
  simpa using hz i

theorem ideal_descend {r : Nat} (φ : R →+* S)
    (hinj : Function.Injective φ) (g : Fin r → R)
    (hz : ∀ i, φ (g i)=0) : Closure.equationsIdeal g=⊥ := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := congrFun (residuals_descend φ hinj g hz) i
    simpa using he
  · exact bot_le

end Descent
end Brent.Paper2.RelativeClosure
