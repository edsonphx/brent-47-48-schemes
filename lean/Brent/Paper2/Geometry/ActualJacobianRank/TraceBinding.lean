import Brent.Paper2.Geometry.ActualJacobianRank.VectorBindings

namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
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

/-- A single exact computation binds the complete cached elimination
output to the original generator (including all operations and owners). -/
private theorem raw_binding :
    buildRaw 3 2304 cachedOriginal = DPS48KernelTraceData.fullRaw := by
  decide +kernel

theorem trace_eq_cached : trace = cachedTrace := by
  unfold trace build cachedTrace
  rw [original_eq_cached, raw_binding]

end

end Brent.Paper2.ActualJacobianKernel
