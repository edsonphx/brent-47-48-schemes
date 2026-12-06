import Brent.Paper2.Rank.Original
import Brent.Paper2.TensorSlices.Binary

/-! Original half-residual and augmented columns, independent of elimination. -/
namespace Brent.Paper2
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def residualInt (p : BinaryPoint) (e : EquationIndex Vertex) : Int :=
  (binaryInt p).entry e.1 e.2.1 e.2.2 -
    matrixMultiplicationEntry Int e.1 e.2.1 e.2.2

def halfResidual (p : BinaryPoint) (e : EquationIndex Vertex) : Int :=
  residualInt p e / 2

/-- Local coefficient-map identity. Keep the original residual independent of
embedding-dimension machinery, which provides the same general identity. -/
private theorem residual_entry_map {R S α ι : Type*} [CommRing R] [CommRing S]
    [Fintype ι] (f : R →+* S) (d : Decomposition R α ι) (a b c : α × α) :
    (d.map f).entry a b c = f (d.entry a b c) := by
  simp [Decomposition.entry, Decomposition.map, map_sum, map_mul]

theorem residual_even (p : BinaryPoint) (e : EquationIndex Vertex) :
    (2 : Int) ∣ residualInt p e := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have h := binary_solves p e.1 e.2.1 e.2.2
  change ((binaryInt p).map (Int.castRingHom (ZMod 2))).entry _ _ _ = _ at h
  rw [residual_entry_map] at h
  change ((binaryInt p).entry e.1 e.2.1 e.2.2 : ZMod 2) = _ at h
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

end Brent.Paper2
