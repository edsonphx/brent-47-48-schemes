import Brent.Paper2.Orbit.DPS48Data
import Brent.Paper2.Rank.DPS48KernelTraceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def cachedTrace : Trace 141 2304 141 :=
  traceOfRaw DPS48KernelTraceData.orbitRaw

set_option Elab.async false in
private theorem raw_binding :
    buildRaw 3 2304 original = DPS48KernelTraceData.orbitRaw := by
  decide +kernel

/-- The cached prefix is bound to the unchanged original orbit trace.
Its row, pivot, coverage and ordering checks retain their exact statements. -/
theorem trace_eq_cached : trace = cachedTrace := by
  unfold trace build cachedTrace
  rw [raw_binding]

theorem steps : ∀ i : Fin 141, checkStep 3 original trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem pivots : ∀ i : Fin 141, checkPivot 3 trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem cover : ∀ i : Fin 141, checkCover trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem order : ∀ i : Fin 140, checkOrder trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      (Set.range (fun i : Fin 141 => fun x : V48 => (rowInt i x : ZMod 3))))=141 := by
  have h := rank_of_checks (p:=3) (by decide) (variableNumber 48)
    original trace steps pivots cover (order_of_checks _ order)
  have he : (fun i : Fin 141 => SparseRow.decode (K:=ZMod 3)
      (fun x : V48 => (variableNumber 48 x).val) (original i)) =
      fun i x => (rowInt i x : ZMod 3) := by
    funext i x
    rw [SparseRow.decode,original_entry]
  rw [he] at h
  exact h

end Brent.Paper2.Orbit.DPS48
