import Brent.Paper2.Nonlinear.ReceivingAnchor
import Brent.Paper2.Nonlinear.PhysicalAnchorBinding
import Brent.Paper2.Nonlinear.EtaArchive

/-! The reference pencil is constructed directly from the actual
receiving and donor source, before any choice of rank witness. -/
namespace Brent.Paper2.Nonlinear.PhysicalReference
open scoped BigOperators
open Receiving
open PhysicalSource

variable {K : Type*} [Field K] [DecidableEq K]

def weightedZ (b : GraphBase K) : M8 (K := K) :=
  cache ((R b.physical 1).transpose * Om b.physical * Q b * D b.physical 1)

def rulingRatio (b : GraphBase K) : K :=
  ruling b (gauge b) 1 / ruling b (gauge b) 0

def refR (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (R b.physical 0 + x • R b.physical 1)

def refU (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (inv (cache ((refR b x).transpose * Om b.physical)) * weightedZ b)

def refJ0 (b : GraphBase K) (x : K) : M8 (K := K) := inv (refR b x)

def refA (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (refU b x * refJ0 b x)

def refS (b : GraphBase K) (x : K) : K :=
  (∑ i : Fin 4, refA b x (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))/2

def refB (b : GraphBase K) (x : K) : K :=
  (refS b x • refA b x - refA b x * refA b x) 0 0

def refJ1 (b : GraphBase K) (x : K) : M8 (K := K) :=
  cache (refJ0 b x * (refS b x • (1 : M8 (K := K)) - refA b x))

theorem reference_pairing (b : GraphBase K) (x : K)
    (h : ((refR b x).transpose * Om b.physical).det ≠ 0) :
    (refR b x).transpose * Om b.physical * refU b x = weightedZ b := by
  rw [refU, cache_eq, cache_eq, ← mul_assoc, inv_right _ h, one_mul]

theorem reference_inverse (b : GraphBase K) (x : K)
    (h : (refR b x).det ≠ 0) :
    refR b x * refJ0 b x = 1 := inv_right _ h

theorem reference_inverse_left (b : GraphBase K) (x : K)
    (h : (refR b x).det ≠ 0) :
    refJ0 b x * refR b x = 1 := inv_left _ h

-- The source checks below identify the characteristic-zero anchor input.
-- They do not assert generic vanishing from the anchor.
theorem anchor_physical : anchorBase.physical = PhysicalSource.anchor := by
  change PhysicalSource.Base.mk (3 : Rat) 5 6 3 (-6)
    (4*3*5*(-5/2)/(3+5)^2-(-6)) =
      PhysicalSource.Base.mk (3 : Rat) 5 6 3 (-6) (117/32)
  congr 1 <;> decide +kernel

theorem anchor_X : Receiving.X anchorBase = PhysicalSource.X := by
  unfold Receiving.X PhysicalSource.X
  rw [cache_eq, anchor_physical]
  rw [inv_of_left _ _ (Matrix.ext PhysicalSource.donorInv_entries)]

theorem anchor_Q : Receiving.Q anchorBase = PhysicalSource.weighted := by
  unfold Receiving.Q PhysicalSource.weighted
  rw [cache_eq, anchor_X, anchor_physical]
  rfl

theorem weightedZ_anchor : weightedZ anchorBase = PhysicalSource.Z := by
  unfold weightedZ PhysicalSource.Z
  rw [cache_eq, anchor_Q, anchor_physical]

theorem weightedZ_binding (i j : Fin 8) :
    weightedZ anchorBase i j = PhysicalSource.archivedZ i j := by
  rw [weightedZ_anchor]
  exact PhysicalSource.Z_binding i j

theorem rulingRatio_anchor : rulingRatio anchorBase = OddRuling.raw.getD 2 0 := by
  unfold rulingRatio
  rw [anchor_ruling 1, anchor_ruling 0]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mixing_anchor : ∀ i : Fin 3, ∀ j : Fin 4,
    mixing anchorBase (gauge anchorBase) anchorEta i j =
      OddRuling.raw.getD (387+4*i.val+j.val) 0 := by decide +kernel

theorem actual_mixing_anchor (i : Fin 3) (j : Fin 4) :
    mixing anchorBase (gauge anchorBase) (EtaArchive.actualSource anchorBase).eta i j =
      OddRuling.raw.getD (387+4*i.val+j.val) 0 := by
  rw [EtaArchive.source_at_anchor]
  exact mixing_anchor i j

end Brent.Paper2.Nonlinear.PhysicalReference
