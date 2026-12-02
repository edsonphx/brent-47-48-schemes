import Brent.Paper2.Nonlinear.EtaCorrectionValue
import Brent.Paper2.Nonlinear.ReceivingAnchor

/-! The full-field four-slot correction, with shared integer
polynomial factors. Each encoded term consists of n base-64
exponents followed by a zigzag signed integer coefficient.
These are exact factorizations of eta-original/{0,1,2,3}.txt
and the original adjugate denominator, not an interpolation
through the rational rank witness. -/
namespace Brent.Paper2.Nonlinear.Receiving.EtaArchive
open scoped BigOperators

variable {K : Type*} [Field K]

def actualSource (b : GraphBase K) : Source K := ⟨b,correction b⟩

theorem trace_zero (A T z w : K) (i : Fin 4) :
    slot A T z w i 0+slot A T z w i 3=0 := by
  simp [slot]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem slots_at_anchor : ∀ i j : Fin 4,
    slot (3 : Rat) 5 (-6) (117/32) i j=anchorSlots i j := by decide

theorem denominator_at_anchor :
    denominator (3 : Rat) 5 6 3 (-6) (117/32)=anchorDen := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem correction_at_anchor : ∀ j : Fin 3, correction anchorBase j=anchorEta j := by decide

theorem source_at_anchor : actualSource anchorBase=anchorSource := by
  unfold actualSource anchorSource
  congr 1
  exact funext correction_at_anchor

end Brent.Paper2.Nonlinear.Receiving.EtaArchive
