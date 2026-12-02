import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex07 (i : Fin 16) : Fin 512 := ⟨112+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock07 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex07 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock07 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex07 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex07 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock07 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock07 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex07 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock07 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex07 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex07 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock07 i)
end Brent.Paper2.Archive.ActualTransport
