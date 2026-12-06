import Brent.Paper2.BinaryLift.Original
import Brent.Paper2.PackedRightInverse

/-! A dual obstruction certifies non-membership directly. Each original sparse
Jacobian column is tested against a one-bit output, not an augmented matrix. -/
namespace Brent.Paper2
open Brent.PackedRank Brent.PackedRank.RightInverse
open scoped BigOperators

def dualRow (mask : Nat) (j : Fin 4096) : Row :=
  ⟨if mask.testBit j.val then 1 else 0, 0⟩

theorem dualRow_valid (mask : Nat) (j : Fin 4096) :
    (dualRow mask j).Valid := by
  simp [dualRow,Row.Valid]

def dualFunctional (mask : Nat) :
    (EquationIndex Vertex → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ j : Fin 4096,
    if mask.testBit j.val then v (equationNumber.symm j) else 0
  map_add' x y := by
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  map_smul' c x := by
    change (∑ j : Fin 4096, if mask.testBit j.val then
      c * x (equationNumber.symm j) else 0) =
      c * (∑ j : Fin 4096, if mask.testBit j.val then
        x (equationNumber.symm j) else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp

set_option maxRecDepth 100000 in
theorem dual_value (mask : Nat) (xs : SparseRow.Row) :
    dualFunctional mask (SparseRow.decode (K := ZMod 2)
      (fun e : EquationIndex Vertex => (equationNumber e).val) xs) =
      value 2 (applySparse 2 (dualRow mask) xs) 0 := by
  rw [applySparse_value (by decide : (2 : Nat) = 2 ∨ 2 = 3) _
    (dualRow_valid mask)]
  -- Expose the summand through projection lemmas rather than a large
  -- definitional-equality change across the entire Fin 4096 sum.
  simp only [dualFunctional, LinearMap.coe_mk, AddHom.coe_mk, SparseRow.decode_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Equiv.apply_symm_apply]
  by_cases h : mask.testBit j.val = true <;>
    simp [dualRow,value,bitVal,h]

def dualCheck (p : BinaryPoint) (mask : Nat) (i : Fin 2256) : Bool :=
  decide (applySparse 2 (dualRow mask) (binaryOriginal p i) = zero)

def residualCheck (p : BinaryPoint) (mask : Nat) : Bool :=
  decide (dualFunctional mask (fun e => (halfResidual p e : ZMod 2)) = 1)

theorem dual_jacobian_zero (p : BinaryPoint) (mask : Nat)
    (h : ∀ i, dualCheck p mask i = true) (x : Variable Vertex Term47) :
    dualFunctional mask
      (fun e : EquationIndex Vertex => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) = 0 := by
  let i := variableNumber 47 x
  have he : SparseRow.decode (K := ZMod 2)
      (fun e : EquationIndex Vertex => (equationNumber e).val) (binaryOriginal p i) =
      (fun e : EquationIndex Vertex => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) := by
    funext e
    simp only [i,binaryOriginal,SparseRow.decode,Equiv.symm_apply_apply,
      sparseJacobianColumn_correct]
    exact (jacobianColumn_cast (binaryInt p) x e).symm
  rw [← he,dual_value]
  have hz : applySparse 2 (dualRow mask) (binaryOriginal p i) = zero :=
    of_decide_eq_true (h i)
  rw [hz,value_zero]

end Brent.Paper2
