import Brent.Paper2.Archive.Transport.Data
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def coeffIndex06 (i : Fin 18) : Idx := ⟨108+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficientBlock06 : ∀ i : Fin 18,
    check (coefficientError actual (coeffIndex06 i))=true := by decide +kernel
end Brent.Paper2.Archive.ActualTransport
