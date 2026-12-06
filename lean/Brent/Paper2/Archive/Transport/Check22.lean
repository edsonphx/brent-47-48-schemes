import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex22 (i : Fin 16) : Fin 512 := ⟨352+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock22 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex22 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock22 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex22 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex22 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock22 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock22 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex22 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock22 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex22 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex22 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock22 i)
end Brent.Paper2.Archive.ActualTransport
