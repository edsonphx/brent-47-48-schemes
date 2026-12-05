import Brent.Differential
import Brent.Paper2.Data
import Brent.SparseRow
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators

namespace Brent.Paper2

private abbrev MatrixCoordinate := Vertex × Vertex

private def coordinateNumber : MatrixCoordinate ≃ Fin 16 :=
  finProdFinEquiv

private def modeNumber : Mode ≃ Fin 3 where
  toFun m := match m with
    | .u => 0
    | .v => 1
    | .w => 2
  invFun i := ![Mode.u, Mode.v, Mode.w] i
  left_inv m := by cases m <;> rfl
  right_inv := by decide

/-- Appendix A.1's numbering, `48s + 16m + a`. -/
def variableNumber (r : Nat) : Variable Vertex (Fin r) ≃ Fin (r * 48) :=
  (Equiv.prodCongr (Equiv.refl (Fin r))
    ((Equiv.prodCongr modeNumber coordinateNumber).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Appendix A.1's numbering, `256a + 16b + c`. -/
def equationNumber : EquationIndex Vertex ≃ Fin 4096 :=
  (Equiv.prodCongr coordinateNumber
    ((Equiv.prodCongr coordinateNumber coordinateNumber).trans finProdFinEquiv)).trans
      finProdFinEquiv

private def twoCoordinates : MatrixCoordinate × MatrixCoordinate ≃ Fin 256 :=
  (Equiv.prodCongr coordinateNumber coordinateNumber).trans finProdFinEquiv

private def sparseColumnBlock (place : MatrixCoordinate × MatrixCoordinate → EquationIndex Vertex)
    (value : MatrixCoordinate × MatrixCoordinate → ℤ) : SparseRow.Row :=
  SparseRow.ofIndexed fun i =>
    let x := twoCoordinates.symm i
    ((equationNumber (place x)).val, value x)

private theorem coefficient_block
    (place : MatrixCoordinate × MatrixCoordinate → EquationIndex Vertex)
    (value : MatrixCoordinate × MatrixCoordinate → ℤ) (e : EquationIndex Vertex) :
    SparseRow.coefficient (equationNumber e).val (sparseColumnBlock place value) =
      ∑ x, if place x = e then value x else 0 := by
  rw [sparseColumnBlock, SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]
  exact twoCoordinates.symm.sum_comp (fun x => if place x = e then value x else 0)

/-- Sparse reconstruction of Jacobian columns directly from the signed recursive point. -/
def sparseJacobianColumn {r : Nat} (p : Decomposition Int Vertex (Fin r))
    (x : Variable Vertex (Fin r)) : SparseRow.Row :=
  let (s, m, a) := x
  match m with
  | .u => sparseColumnBlock (fun (b, c) => (a, b, c)) (fun (b, c) => p.v s b * p.w s c)
  | .v => sparseColumnBlock (fun (b, c) => (b, a, c)) (fun (b, c) => p.u s b * p.w s c)
  | .w => sparseColumnBlock (fun (b, c) => (b, c, a)) (fun (b, c) => p.u s b * p.v s c)

theorem sparseJacobianColumn_correct {r : Nat} (p : Decomposition Int Vertex (Fin r))
    (x : Variable Vertex (Fin r))
    (e : EquationIndex Vertex) :
    SparseRow.coefficient (equationNumber e).val (sparseJacobianColumn p x) =
      p.jacobianColumn x e.1 e.2.1 e.2.2 := by
  obtain ⟨s, m, x⟩ := x
  obtain ⟨a, b, c⟩ := e
  rw [Decomposition.jacobianColumn_eq]
  cases m <;>
    simp [sparseJacobianColumn, coefficient_block, Fintype.sum_prod_type, Prod.mk.injEq,
      ite_and, and_left_comm]

/-- The actual differential for any ordered table, not an unrelated rank matrix. -/
noncomputable def differential {r : Nat} {K : Type*} [Field K]
    (p : Decomposition K Vertex (Fin r)) :
    (Variable Vertex (Fin r) → K) →ₗ[K] (EquationIndex Vertex → K) :=
  Matrix.mulVecLin (fun e x => p.jacobianColumn x e.1 e.2.1 e.2.2)

theorem jacobianColumn_cast {r : Nat} {K : Type*} [CommRing K]
    (p : Decomposition Int Vertex (Fin r))
    (x : Variable Vertex (Fin r)) (e : EquationIndex Vertex) :
    (p.map (Int.castRingHom K)).jacobianColumn x e.1 e.2.1 e.2.2 =
      (p.jacobianColumn x e.1 e.2.1 e.2.2 : K) := by
  obtain ⟨s,m,a⟩ := x
  cases m with
  | u => by_cases h : a = e.1 <;>
      simp [Decomposition.jacobianColumn_eq,Decomposition.map,h]
  | v => by_cases h : a = e.2.1 <;>
      simp [Decomposition.jacobianColumn_eq,Decomposition.map,h]
  | w => by_cases h : a = e.2.2 <;>
      simp [Decomposition.jacobianColumn_eq,Decomposition.map,h]

theorem rank_of_sparse_trace {r n : Nat} {K : Type*} [Field K]
    (p : Decomposition Int Vertex (Fin r))
    (h : Module.finrank K (Submodule.span K (Set.range (fun i : Fin (r * 48) =>
      SparseRow.decode (K := K) (fun e : EquationIndex Vertex => (equationNumber e).val)
        (sparseJacobianColumn p ((variableNumber r).symm i))))) = n) :
    Module.finrank K (Submodule.span K (Set.range (fun x : Variable Vertex (Fin r) =>
      fun e : EquationIndex Vertex => (p.map (Int.castRingHom K)).jacobianColumn
        x e.1 e.2.1 e.2.2))) = n := by
  have hs : ∀ x : Variable Vertex (Fin r), (fun e : EquationIndex Vertex =>
      (p.map (Int.castRingHom K)).jacobianColumn x e.1 e.2.1 e.2.2) =
      SparseRow.decode (K := K) (fun e : EquationIndex Vertex => (equationNumber e).val)
        (sparseJacobianColumn p x) := by
    intro x
    funext e
    rw [jacobianColumn_cast, SparseRow.decode, sparseJacobianColumn_correct]
  have hfun : (fun x : Variable Vertex (Fin r) =>
      fun e : EquationIndex Vertex => (p.map (Int.castRingHom K)).jacobianColumn
        x e.1 e.2.1 e.2.2) =
      fun x => SparseRow.decode (K := K)
        (fun e : EquationIndex Vertex => (equationNumber e).val)
        (sparseJacobianColumn p x) := funext hs
  rw [hfun]
  have hrange :
      Set.range (fun x : Variable Vertex (Fin r) =>
        SparseRow.decode (K := K)
          (fun e : EquationIndex Vertex => (equationNumber e).val)
          (sparseJacobianColumn p x)) =
      Set.range (fun i : Fin (r * 48) =>
        SparseRow.decode (K := K)
          (fun e : EquationIndex Vertex => (equationNumber e).val)
          (sparseJacobianColumn p ((variableNumber r).symm i))) := by
    ext f
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨variableNumber r x, by simp⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(variableNumber r).symm i, rfl⟩
  rw [hrange]
  exact h

/-- Rank lower bounds transfer from the original numbered sparse columns
without requiring a numerical upper-rank certificate. -/
theorem rank_ge_of_sparse_trace {r n : Nat} {K : Type*} [Field K]
    (p : Decomposition Int Vertex (Fin r))
    (h : n ≤ Module.finrank K (Submodule.span K (Set.range
      (fun i : Fin (r * 48) => SparseRow.decode (K := K)
        (fun e : EquationIndex Vertex => (equationNumber e).val)
        (sparseJacobianColumn p ((variableNumber r).symm i)))))) :
    n ≤ Module.finrank K (Submodule.span K (Set.range
      (fun x : Variable Vertex (Fin r) => fun e : EquationIndex Vertex =>
        (p.map (Int.castRingHom K)).jacobianColumn x e.1 e.2.1 e.2.2))) := by
  let m := Module.finrank K (Submodule.span K (Set.range
    (fun i : Fin (r * 48) => SparseRow.decode (K := K)
      (fun e : EquationIndex Vertex => (equationNumber e).val)
      (sparseJacobianColumn p ((variableNumber r).symm i)))))
  have he := rank_of_sparse_trace (K := K) (n := m) p rfl
  rw [he]
  exact h

theorem nullity_of_rank {r n : Nat} {K : Type*} [Field K]
    (p : Decomposition K Vertex (Fin r))
    (h : Module.finrank K (Submodule.span K (Set.range (fun x : Variable Vertex (Fin r) =>
      fun e : EquationIndex Vertex => p.jacobianColumn x e.1 e.2.1 e.2.2))) = n) :
    Module.finrank K (LinearMap.ker (differential p)) = r * 48 - n := by
  have hr := (differential p).finrank_range_add_finrank_ker
  unfold differential at hr
  rw [Matrix.range_mulVecLin, Module.finrank_pi] at hr
  have hc : Fintype.card (Variable Vertex (Fin r)) = r * 48 := by
    simp [Variable, Vertex, Fintype.card_prod, show Fintype.card Mode = 3 by decide]
  rw [hc] at hr
  change Module.finrank K (Submodule.span K (Set.range (fun x : Variable Vertex (Fin r) =>
      fun e : EquationIndex Vertex => p.jacobianColumn x e.1 e.2.1 e.2.2))) +
      Module.finrank K (LinearMap.ker (differential p)) = r * 48 at hr
  rw [h] at hr
  omega

end Brent.Paper2
