import Brent.Paper2.Archive.Transport.Data
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def coeffIndex00 (i : Fin 18) : Idx := ⟨0+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficientBlock00 : ∀ i : Fin 18,
    check (coefficientError actual (coeffIndex00 i))=true := by decide
end Brent.Paper2.Archive.ActualTransport
