import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def coeffIndex00 (i : Fin 18) : Idx := ⟨0+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem coefficientSourceBlock00 : ∀ i : Fin 18,
    check (coefficientError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (coeffIndex00 i))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficientBlock00 : ∀ i : Fin 18,
    check (coefficientError actual (coeffIndex00 i))=true := by
  intro i
  exact (congrArg (fun d => check (coefficientError d (coeffIndex00 i)))
    SourceReader.actual_eq_reader).trans (coefficientSourceBlock00 i)
end Brent.Paper2.Archive.ActualTransport
