import Brent.Paper2.Rank.Base
import Brent.Paper2.BinaryLift.Witness
import Brent.Paper2.TensorSlices.Binary

/-! The characteristic-two obstruction is attached to the original binary
tables. Its augmented column is F(p)/2, not an arbitrary nonzero vector.
The certificate is for non-membership in the actual Jacobian image.
The all-ramified local-ring consequence is a separate step. -/
namespace Brent.Paper2
open Brent.PackedRank
open scoped BigOperators

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def residualInt (p : BinaryPoint) (e : EquationIndex Vertex) : Int :=
  (binaryInt p).entry e.1 e.2.1 e.2.2 -
    matrixMultiplicationEntry Int e.1 e.2.1 e.2.2

def halfResidual (p : BinaryPoint) (e : EquationIndex Vertex) : Int :=
  residualInt p e / 2

theorem residual_even (p : BinaryPoint) (e : EquationIndex Vertex) :
    (2 : Int) ∣ residualInt p e := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have h := binary_solves p e.1 e.2.1 e.2.2
  change ((binaryInt p).map (Int.castRingHom (ZMod 2))).entry _ _ _ = _ at h
  rw [Decomposition.entry_map] at h
  unfold residualInt
  push_cast
  rw [h]
  unfold matrixMultiplicationEntry
  split_ifs <;> simp

theorem residual_twice (p : BinaryPoint) (e : EquationIndex Vertex) :
    residualInt p e = 2 * halfResidual p e := by
  unfold halfResidual
  obtain ⟨a,ha⟩ := residual_even p e
  rw [ha]
  omega

def residualRow (p : BinaryPoint) : SparseRow.Row :=
  SparseRow.ofIndexed (fun i : Fin 4096 => (i.val,halfResidual p (equationNumber.symm i)))

theorem residualRow_coeff (p : BinaryPoint) (e : EquationIndex Vertex) :
    SparseRow.coefficient (equationNumber e).val (residualRow p) =
      halfResidual p e := by
  rw [residualRow,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def augmentedOriginal (p : BinaryPoint) (i : Fin 2257) : SparseRow.Row :=
  if h : i.val < 2256 then binaryOriginal p ⟨i.val,h⟩ else residualRow p

def augmentedTrace (p : BinaryPoint) : Trace 2257 4096 2118 :=
  BinaryLiftWitness.extendTrace (binaryTrace p) (BinaryLiftWitness.delta p)

private theorem augmentedOriginal_old (p : BinaryPoint) (i : Fin 2256) :
    augmentedOriginal p i.castSucc = binaryOriginal p i := by
  change (if h : i.val < 2256 then binaryOriginal p ⟨i.val,h⟩ else residualRow p) = _
  rw [dif_pos i.isLt]

theorem augmentedStep_old (p : BinaryPoint) (i : Fin 2256) :
    checkStep 2 (augmentedOriginal p) (augmentedTrace p) i.castSucc =
      checkStep 2 (binaryOriginal p) (binaryTrace p) i := by
  simp only [checkStep,augmentedOriginal_old,augmentedTrace,
    BinaryLiftWitness.reduced_old,BinaryLiftWitness.operations_old,
    BinaryLiftWitness.earlier_old,BinaryLiftWitness.replay_old]

theorem augmentedSteps_of_last (p : BinaryPoint)
    (h : ∀ i : Fin 2256, checkStep 2 (binaryOriginal p) (binaryTrace p) i = true)
    (hl : checkStep 2 (augmentedOriginal p) (augmentedTrace p) (Fin.last 2256) = true) :
    ∀ i : Fin 2257, checkStep 2 (augmentedOriginal p) (augmentedTrace p) i = true := by
  intro i
  refine Fin.lastCases hl (fun j => ?_) i
  rw [augmentedStep_old]
  exact h j


end Brent.Paper2
