import Brent.Paper2.Nonlinear.ModularRegularAtCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Entrywise regular matrices over an injective generic embedding.
The declarations here are independent of physical inverse replay
and the rank specialization certificates. -/
namespace Brent.Paper2.Nonlinear.ModularRegularAt
open scoped BigOperators
noncomputable section
variable {R F E : Type*} [CommRing R] [Field F] [Field E]
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq E := Classical.decEq _
variable (C : Context R F E)

def MatAt {I J : Type*} (A : Matrix I J F) (B : Matrix I J E) : Prop :=
  ∀ i j, At C (A i j) (B i j)

theorem matrix_lift {I J : Type*} {A : Matrix I J F} {B : Matrix I J E}
    (h : MatAt C A B) :
    ∃ M : Matrix I J R, M.map C.emb=A ∧ M.map C.mark=B := by
  classical
  let M : Matrix I J R := fun i j => Classical.choose (h i j)
  refine ⟨M,?_,?_⟩
  · ext i j; exact (Classical.choose_spec (h i j)).1
  · ext i j; exact (Classical.choose_spec (h i j)).2

theorem matrix_of_lift {I J : Type*} {A : Matrix I J F} {B : Matrix I J E}
    (M : Matrix I J R) (ha : M.map C.emb=A) (hb : M.map C.mark=B) :
    MatAt C A B := fun i j => ⟨M i j,
      congrFun (congrFun ha i) j,congrFun (congrFun hb i) j⟩

theorem matrix_mul {I J L : Type*} [Fintype J]
    {A : Matrix I J F} {B : Matrix J L F}
    {A₀ : Matrix I J E} {B₀ : Matrix J L E}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀) :
    MatAt C (A*B) (A₀*B₀) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum C Finset.univ _ _ (fun k _ => mul C (ha i k) (hb k j))

theorem matrix_smul {I J : Type*} {x : F} {q : E}
    {A : Matrix I J F} {B : Matrix I J E}
    (hx : At C x q) (hA : MatAt C A B) : MatAt C (x • A) (q • B) := by
  intro i j
  exact mul C hx (hA i j)

theorem matrix_add {I J : Type*}
    {A B : Matrix I J F} {A₀ B₀ : Matrix I J E}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀) :
    MatAt C (A+B) (A₀+B₀) := fun i j => add C (ha i j) (hb i j)

theorem matrix_sub {I J : Type*}
    {A B : Matrix I J F} {A₀ B₀ : Matrix I J E}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀) :
    MatAt C (A-B) (A₀-B₀) := fun i j => sub C (ha i j) (hb i j)

theorem matrix_one {I : Type*} [DecidableEq I] :
    MatAt C (1 : Matrix I I F) (1 : Matrix I I E) := by
  intro i j
  by_cases h : i=j
  · simp [Matrix.one_apply,h,one]
  · simp [Matrix.one_apply,h,zero]

theorem matrix_zero {I J : Type*} :
    MatAt C (0 : Matrix I J F) (0 : Matrix I J E) := fun _ _ => zero C

/-- Entrywise regularity is stable under transpose. -/
theorem matrix_transpose {I J : Type*} {A : Matrix I J F} {B : Matrix I J E}
    (h : MatAt C A B) : MatAt C A.transpose B.transpose :=
  fun i j => h j i

theorem matrix_pow {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I F} {B : Matrix I I E}
    (h : MatAt C A B) (n : Nat) : MatAt C (A^n) (B^n) := by
  induction n with
  | zero => simpa only [pow_zero] using matrix_one (I:=I) C
  | succ n ih => simpa only [pow_succ] using matrix_mul C ih h

theorem matrix_det {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I F} {B : Matrix I I E}
    (h : MatAt C A B) : At C A.det B.det := by
  obtain ⟨M,he,hm⟩ := matrix_lift C h
  exact ⟨M.det,by rw [RingHom.map_det,RingHom.mapMatrix_apply,he],
    by rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]⟩

end
end Brent.Paper2.Nonlinear.ModularRegularAt
