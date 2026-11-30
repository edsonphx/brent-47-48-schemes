import Brent.Paper2.Archive.Transport.Data
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex16 (i : Fin 16) : Fin 512 := ⟨256+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock16 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex16 i)))=true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock16 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex16 i)))=true := by decide
end Brent.Paper2.Archive.ActualTransport
