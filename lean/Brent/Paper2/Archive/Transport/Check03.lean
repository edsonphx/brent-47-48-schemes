import Brent.Paper2.Archive.Transport.Data
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex03 (i : Fin 16) : Fin 512 := ⟨48+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock03 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex03 i)))=true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock03 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex03 i)))=true := by decide
end Brent.Paper2.Archive.ActualTransport
