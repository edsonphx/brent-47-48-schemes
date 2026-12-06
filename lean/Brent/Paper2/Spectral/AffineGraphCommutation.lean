import Mathlib.Algebra.Ring.Commute

/-! Affine graph commutation over an arbitrary ring. The proof uses
closure of commutation under sums, differences, and products. -/
namespace Brent.Paper2.Spectral

section Ring
variable {A : Type*} [Ring A]

/-- The common-quadric relation and the inverse graph automatically
supply the first transfer commutator. -/
theorem affine_graph_commute (T W X Z α β d : A)
    (hTW : Commute T W)
    (hα : ∀ x : A, Commute α x) (hβ : ∀ x : A, Commute β x)
    (hd : ∀ x : A, Commute d x)
    (hX : X = α*(T+W)) (hZ : Z = β*(T-W)-d) :
    Commute X Z := by
  rw [hX,hZ]
  have h1 : Commute (T+W) (T-W) :=
    ((Commute.refl T).sub_right hTW).add_left
      (hTW.symm.sub_right (Commute.refl W))
  have h2 : Commute (α*(T+W)) (β*(T-W)) :=
    ((hα β).mul_right (hα (T-W))).mul_left
      ((hβ (T+W)).symm.mul_right h1)
  exact h2.sub_right (hd (α*(T+W))).symm

end Ring
end Brent.Paper2.Spectral
