import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex30 (i : Fin 16) : Fin 512 := ⟨480+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock30 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex30 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock30 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex30 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex30 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock30 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock30 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex30 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock30 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex30 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex30 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock30 i)
end Brent.Paper2.Archive.ActualTransport
