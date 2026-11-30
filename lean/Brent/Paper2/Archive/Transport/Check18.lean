import Brent.Paper2.Archive.Transport.Data
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex18 (i : Fin 16) : Fin 512 := ⟨288+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock18 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex18 i)))=true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock18 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex18 i)))=true := by decide
end Brent.Paper2.Archive.ActualTransport
