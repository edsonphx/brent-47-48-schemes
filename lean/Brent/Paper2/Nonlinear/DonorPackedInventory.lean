import Brent.Paper2.Nonlinear.DonorPackedFrame

/-! Explicit audit inventory: 164 source bidegrees of the original
experiment, grouped by the 16 row-major scalar entries. This inventory
does not assert that the source has no other terms. The Lean replay
extracts these coefficients from the reflected source, verifies each,
and also verifies all unlisted coefficients. -/

namespace Brent.Paper2.Nonlinear.DonorPackedInventory

def slots : Fin 16 → List (Nat × Nat) :=
  ![[(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,2)],
    [(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(3,2),(3,3)],
    [(0,2),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,2)],
    [(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,2),(2,3)],
    [(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,1),(4,2)],
    [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,2)],
    [(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,1),(3,2)],
    [(0,2),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,2)],
    [(1,2),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(4,2)],
    [(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,2),(3,3)],
    [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,2)],
    [(0,2),(0,3),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(2,3),(2,4),(3,2),(3,3)],
    [(2,1),(2,2),(3,0),(3,1),(3,2),(3,3),(4,1),(4,2)],
    [(1,2),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(4,2)],
    [(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,1),(4,2)],
    [(0,2),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,2)]]

def allSlots : List (Fin 16 × (Nat × Nat)) :=
  (List.ofFn fun i : Fin 16 => (slots i).map fun sr => (i,sr)).flatten

theorem slot_count : allSlots.length = 164 := by
  decide +kernel

theorem slot_unique : allSlots.Nodup := by
  decide +kernel

end Brent.Paper2.Nonlinear.DonorPackedInventory
