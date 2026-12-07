import Brent.Paper2.BinaryOrbit.SelectedEquations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact square-zero correction for the selected Brent equations.
This is a ring-theoretic step toward formal smoothness of the actual
local quotient; it is not a statement about openness of the orbit. -/
namespace Brent.Paper2.BinaryOrbit
open scoped BigOperators

noncomputable section

variable {B : Type} [CommRing B]

def correctionOf (v : Variable Vertex Term47 → B) :
    Decomposition B Vertex Term47 where
  u s a := v (s,.u,a)
  v s a := v (s,.v,a)
  w s a := v (s,.w,a)

@[simp] theorem correctionOf_coordinates (v : Variable Vertex Term47 → B)
    (x : Variable Vertex Term47) : (correctionOf v).coordinates x = v x := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

private theorem square_zero_mul (I : Ideal B) (hI : I^2 = ⊥)
    {a b : B} (ha : a ∈ I) (hb : b ∈ I) : a*b=0 := by
  have h : a*b ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul ha hb
  rw [hI] at h
  exact Ideal.mem_bot.mp h

/-- The actual cubic Taylor expansion has no higher terms when every
correction coordinate belongs to a square-zero ideal. -/
theorem entry_square_zero (d : Decomposition B Vertex Term47)
    (I : Ideal B) (hI : I^2 = ⊥)
    (v : Variable Vertex Term47 → B) (hv : ∀ x, v x ∈ I)
    (a b c : MatEntry) :
    (d.line (correctionOf v) 1).entry a b c =
      d.entry a b c + d.jacobianEntry (correctionOf v) a b c := by
  have hu (s : Term47) : (correctionOf v).u s a ∈ I := hv _
  have hv' (s : Term47) : (correctionOf v).v s b ∈ I := hv _
  have hw (s : Term47) : (correctionOf v).w s c ∈ I := hv _
  have hQ : d.quadraticEntry (correctionOf v) a b c = 0 := by
    unfold Decomposition.quadraticEntry
    apply Finset.sum_eq_zero
    intro s _
    have h1 := square_zero_mul I hI (hu s) (hv' s)
    have h2 := square_zero_mul I hI (hu s) (hw s)
    have h3 := square_zero_mul I hI (hv' s) (hw s)
    rw [h1,zero_mul,mul_right_comm ((correctionOf v).u s a) (d.v s b),
      h2,zero_mul,mul_assoc,h3,mul_zero]
    simp
  have hC : (correctionOf v).entry a b c = 0 := by
    unfold Decomposition.entry
    apply Finset.sum_eq_zero
    intro s _
    rw [square_zero_mul I hI (hu s) (hv' s),zero_mul]
  rw [Decomposition.entry_line,hQ,hC]
  ring

def selectedMinor {n : Nat} (d : Decomposition B Vertex Term47)
    (eqn : Fin n → Eq47) (col : Fin n → Variable Vertex Term47) :
    Matrix (Fin n) (Fin n) B :=
  Matrix.of fun i j => d.jacobianColumn (col j)
    (eqn i).1 (eqn i).2.1 (eqn i).2.2

def selectedResidual {n : Nat} (d : Decomposition B Vertex Term47)
    (eqn : Fin n → Eq47) (i : Fin n) : B :=
  d.entry (eqn i).1 (eqn i).2.1 (eqn i).2.2 -
    matrixMultiplicationEntry B (eqn i).1 (eqn i).2.1 (eqn i).2.2

/-- No injectivity assumption on the column selector is needed for this
linear identity. Repeated indices are summed, not overwritten. -/
theorem selected_correction_linear {n : Nat}
    (d : Decomposition B Vertex Term47) (eqn : Fin n → Eq47)
    (col : Fin n → Variable Vertex Term47) (w : Fin n → B) (i : Fin n) :
    d.jacobianEntry
      (correctionOf (fun x => ∑ j, if x = col j then w j else 0))
      (eqn i).1 (eqn i).2.1 (eqn i).2.2 =
    (selectedMinor d eqn col).mulVec w i := by
  classical
  rw [Decomposition.jacobianEntry_eq_sum]
  simp only [correctionOf_coordinates,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  change (∑ j, w j * d.jacobianColumn (col j)
    (eqn i).1 (eqn i).2.1 (eqn i).2.2) = _
  simp only [selectedMinor,Matrix.mulVec,dotProduct,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- A unit actual Jacobian minor corrects arbitrary selected-equation
residuals in a square-zero ideal, preserving the lifted coordinates
modulo that ideal. No restriction on characteristic or ramification. -/
theorem square_zero_correct_selected {n : Nat}
    (d : Decomposition B Vertex Term47) (eqn : Fin n → Eq47)
    (col : Fin n → Variable Vertex Term47)
    (I : Ideal B) (hI : I^2 = ⊥)
    (hres : ∀ i, selectedResidual d eqn i ∈ I)
    (hdet : IsUnit (selectedMinor d eqn col).det) :
    ∃ e : Decomposition B Vertex Term47,
      (∀ x, e.coordinates x - d.coordinates x ∈ I) ∧
      ∀ i, selectedResidual e eqn i = 0 := by
  classical
  let M := selectedMinor d eqn col
  let w : Fin n → B := M⁻¹.mulVec (fun i => -selectedResidual d eqn i)
  have hw (j : Fin n) : w j ∈ I := by
    change (∑ i, M⁻¹ j i * (-selectedResidual d eqn i)) ∈ I
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.neg_mem _ (hres i))
  have hMw : M.mulVec w = fun i => -selectedResidual d eqn i := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M hdet,Matrix.one_mulVec]
  let v : Variable Vertex Term47 → B :=
    fun x => ∑ j, if x = col j then w j else 0
  have hv (x : Variable Vertex Term47) : v x ∈ I := by
    apply Ideal.sum_mem
    intro j _
    split_ifs <;> first | exact hw j | exact Ideal.zero_mem _
  let e := d.line (correctionOf v) 1
  refine ⟨e,?_,?_⟩
  · intro x
    have he : e.coordinates x - d.coordinates x = v x := by
      rcases x with ⟨s,m,a⟩
      cases m <;> simp [e,Decomposition.line,Decomposition.coordinates,correctionOf]
    rw [he]
    exact hv x
  · intro i
    have hlin := selected_correction_linear d eqn col w i
    change d.jacobianEntry (correctionOf v) (eqn i).1 (eqn i).2.1
      (eqn i).2.2 = M.mulVec w i at hlin
    rw [hMw] at hlin
    change e.entry (eqn i).1 (eqn i).2.1 (eqn i).2.2 -
      matrixMultiplicationEntry B (eqn i).1 (eqn i).2.1 (eqn i).2.2 = 0
    rw [show e = d.line (correctionOf v) 1 from rfl,
      entry_square_zero d I hI v hv,hlin]
    unfold selectedResidual
    ring

end
end Brent.Paper2.BinaryOrbit
