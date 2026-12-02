import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex10 (i : Fin 16) : Fin 512 := ⟨160+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock10 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex10 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock10 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex10 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex10 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock10 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock10 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex10 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock10 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex10 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex10 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock10 i)
end Brent.Paper2.Archive.ActualTransport
