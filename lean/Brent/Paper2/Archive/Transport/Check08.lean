import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex08 (i : Fin 16) : Fin 512 := ⟨128+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock08 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex08 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock08 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex08 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex08 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock08 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock08 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex08 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock08 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex08 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex08 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock08 i)
end Brent.Paper2.Archive.ActualTransport
