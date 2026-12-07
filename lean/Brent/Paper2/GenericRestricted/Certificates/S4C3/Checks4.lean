import Brent.Paper2.GenericRestricted.Certificates.S4C3.Data

namespace Brent.Paper2.GenericRestricted.S4C3
open Brent.Paper2.GenericRestricted
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block64 : ∀ k : Fin 8, rowCheck M trace (Fin.ofNat 552 (8*64+k.val)) := by
  decide +kernel

theorem block65 : ∀ k : Fin 8, rowCheck M trace (Fin.ofNat 552 (8*65+k.val)) := by
  decide +kernel

theorem block66 : ∀ k : Fin 8, rowCheck M trace (Fin.ofNat 552 (8*66+k.val)) := by
  decide +kernel

theorem block67 : ∀ k : Fin 8, rowCheck M trace (Fin.ofNat 552 (8*67+k.val)) := by
  decide +kernel

theorem block68 : ∀ k : Fin 8, rowCheck M trace (Fin.ofNat 552 (8*68+k.val)) := by
  decide +kernel

end Brent.Paper2.GenericRestricted.S4C3
