import Brent.Paper2.Nonlinear.EtaCorrectionValue
import Brent.Paper2.Nonlinear.EtaDivisionData
import Brent.Paper2.Nonlinear.ReceivingAnchorData
import Mathlib.Tactic.NormNum

/-! The full-field four-slot correction, with shared integer
polynomial factors. Each encoded term consists of n base-64
exponents followed by a zigzag signed integer coefficient.
These are exact factorizations of eta-original/{0,1,2,3}.txt
and the original adjugate denominator, not an interpolation
through the rational rank witness. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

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
    slot (3 : Rat) 5 (-6) (117/32) i j=anchorSlots i j := by
  let p : PhysicalSource.Base Rat := ⟨3,5,0,0,-6,117/32⟩
  have h7 := EtaDivisionData.f7_binding p
  have h9 := EtaDivisionData.f9_binding p
  have h10 := EtaDivisionData.f10_binding p
  have h16 := EtaDivisionData.f16_binding p
  have h17 := EtaDivisionData.f17_binding p
  have h18 := EtaDivisionData.f18_binding p
  dsimp only [p] at h7 h9 h10 h16 h17 h18
  simp only [slot, factors, h7, h9, h10, h16, h17, h18]
  decide +kernel

theorem denominator_at_anchor :
    denominator (3 : Rat) 5 6 3 (-6) (117/32)=anchorDen := by
  exact (EtaDivisionData.etaDen_binding
    (⟨3,5,6,3,-6,117/32⟩ : PhysicalSource.Base Rat)).trans (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem correction_at_anchor : ∀ j : Fin 3, correction anchorBase j=anchorEta j := by
  intro j
  have hw : anchorBase.physical.w = (117/32 : Rat) := by
    norm_num [GraphBase.physical, OriginalTotal.physicalBase, anchorBase]
  unfold correction
  rw [hw]
  change (∑ i : Fin 4, (![3,6,6*3^2,6^2*3] : Fin 4 → Rat) i *
    slot (3 : Rat) 5 (-6) (117/32) i (Fin.ofNat 4 j.val)) /
      denominator (3 : Rat) 5 6 3 (-6) (117/32) = anchorEta j
  rw [show (6 : Rat)*3^2=54 by norm_num, show (6 : Rat)^2*3=108 by norm_num]
  simp only [slots_at_anchor, denominator_at_anchor]
  rfl

theorem source_at_anchor : actualSource anchorBase=anchorSource := by
  unfold actualSource anchorSource
  congr 1
  exact funext correction_at_anchor

end Brent.Paper2.Nonlinear.Receiving.EtaArchive
