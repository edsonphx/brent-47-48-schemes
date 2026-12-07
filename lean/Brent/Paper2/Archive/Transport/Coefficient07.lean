import Brent.Paper2.Archive.Transport.Data
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def coeffIndex07 (i : Fin 18) : Idx := ⟨126+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficientBlock07 : ∀ i : Fin 18,
    check (coefficientError actual (coeffIndex07 i))=true := by decide +kernel
end Brent.Paper2.Archive.ActualTransport
