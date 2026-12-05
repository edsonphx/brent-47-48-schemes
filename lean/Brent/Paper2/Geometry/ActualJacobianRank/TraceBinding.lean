import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B0
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B1
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B2
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B3
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B4
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B5
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B6
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B7
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B8
import Brent.Paper2.Geometry.ActualJacobianRank.TraceTail.B9

namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Brent.PackedRank.Bounded
open Archive.ActualTransport (split number signed)

def transverse (i : Fin 10) (x : V48) : Int :=
  (dense i).getD (variableNumber 48 x).val 0

def row (i : Fin 151) (x : V48) : Int :=
  if h : i.val<141 then Orbit.DPS48.rowInt ⟨i.val,h⟩ x
  else transverse ⟨i.val-141,by omega⟩ x

def KInt : Matrix (Fin 151) V48 Int := row

def original (i : Fin 151) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 2304 =>
    (j.val,row i ((variableNumber 48).symm j))

theorem original_entry (i : Fin 151) (x : V48) :
    SparseRow.coefficient (variableNumber 48 x).val (original i)=row i x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def trace : Trace 151 2304 151 := build 3 original

/-- The same sparse integer row, without decoding a packed transverse
vector once for each of its 2304 coordinates. -/
def cachedOriginal (i : Fin 151) : SparseRow.Row :=
  if h : i.val < 141 then Orbit.DPS48.original ⟨i.val,h⟩
  else
    let v := cachedDense ⟨i.val - 141, by omega⟩
    SparseRow.ofIndexed fun j : Fin 2304 => (j.val, v.getD j.val 0)

theorem original_eq_cached : original = cachedOriginal := by
  funext i
  by_cases hi : i.val < 141
  · simp only [original, cachedOriginal, row, dif_pos hi, Orbit.DPS48.original]
  · simp only [original, cachedOriginal, row, dif_neg hi, transverse,
      Equiv.apply_symm_apply, dense_binding]

def cachedTrace : Trace 151 2304 151 :=
  traceOfRaw DPS48KernelTraceData.fullRaw

section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem tail_packed (i : Fin 10) : pack 3 (tailOriginal i) = packedTail i := by
  fin_cases i
  · exact tail_packed_0
  · exact tail_packed_1
  · exact tail_packed_2
  · exact tail_packed_3
  · exact tail_packed_4
  · exact tail_packed_5
  · exact tail_packed_6
  · exact tail_packed_7
  · exact tail_packed_8
  · exact tail_packed_9

def packedOriginal (i : Fin 151) : Row :=
  if h : i.val < 141 then Orbit.DPS48.packedSource ⟨i.val,h⟩
  else packedTail ⟨i.val-141,by omega⟩

theorem packed_original (i : Fin 151) :
    pack 3 (cachedOriginal i) = packedOriginal i := by
  by_cases hi : i.val < 141
  · simp only [cachedOriginal,packedOriginal,dif_pos hi]
    exact Orbit.DPS48.packed_original _
  · simp only [cachedOriginal,packedOriginal,dif_neg hi]
    exact tail_packed _

private theorem fullSource_binding (i : Nat) (hi : i < 151) :
    pack 3 (cachedOriginal (Fin.ofNat 151 i)) = fullSourceNat i := by
  have he : Fin.ofNat 151 i = (⟨i,hi⟩ : Fin 151) := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [he,packed_original]
  by_cases h : i < 141
  · simp only [packedOriginal,fullSourceNat,Orbit.DPS48.sourceNat,dif_pos h,if_pos h]
    congr 1
    apply Fin.ext
    exact (Nat.mod_eq_of_lt h).symm
  · simp only [packedOriginal,fullSourceNat,dif_neg h,if_neg h]
    congr 1
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (by omega : i-141 < 10)).symm

private theorem prefix_replay :
    runRows 3 2304 fullSourceNat (List.range 141) (Orbit.DPS48.state 0) =
      Orbit.DPS48.state 141 := by
  calc
    _ = runRows 3 2304 Orbit.DPS48.sourceNat (List.range 141) (Orbit.DPS48.state 0) := by
      apply runRows_congr
      intro i hi
      exact fullSource_prefix i (List.mem_range.mp hi)
    _ = _ := Orbit.DPS48.prefix_replay

private theorem tail_checkpoint0 :
    runRows 3 2304 fullSourceNat (List.range' 141 5) (Orbit.DPS48.state 141) =
      Orbit.DPS48.state 146 := by decide +kernel

private theorem tail_checkpoint1 :
    runRows 3 2304 fullSourceNat (List.range' 146 5) (Orbit.DPS48.state 146) =
      DPS48KernelTraceData.fullRaw := by decide +kernel

/-- Reuse the exact certified 141-row prefix; verify only ten new rows.
The original complete raw trace equality is preserved. -/
private theorem raw_binding :
    buildRaw 3 2304 cachedOriginal = DPS48KernelTraceData.fullRaw := by
  rw [buildRaw_eq_runRows, ← Orbit.DPS48.state_zero]
  calc
    _ = runRows 3 2304 fullSourceNat (List.range 151) (Orbit.DPS48.state 0) := by
      apply runRows_congr
      intro i hi
      exact fullSource_binding i (List.mem_range.mp hi)
    _ = DPS48KernelTraceData.fullRaw := by
      rw [show List.range 151 = List.range 141 ++ (List.range' 141 5 ++ List.range' 146 5) from by decide]
      rw [runRows_append, prefix_replay, runRows_append, tail_checkpoint0]
      exact tail_checkpoint1

theorem trace_eq_cached : trace = cachedTrace := by
  unfold trace build cachedTrace
  rw [original_eq_cached, raw_binding]

theorem cached_eq_bounded : cachedTrace = boundedTrace := rawTrace_eq_bounded

end

end Brent.Paper2.ActualJacobianKernel
