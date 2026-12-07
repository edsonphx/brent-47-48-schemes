import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex16 (i : Fin 16) : Fin 512 := ⟨256+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock16 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex16 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock16 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex16 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex16 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock16 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock16 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex16 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock16 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex16 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex16 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock16 i)
end Brent.Paper2.Archive.ActualTransport
