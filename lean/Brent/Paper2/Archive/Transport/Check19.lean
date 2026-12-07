import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex19 (i : Fin 16) : Fin 512 := ⟨304+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock19 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex19 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock19 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex19 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex19 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock19 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock19 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex19 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock19 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex19 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex19 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock19 i)
end Brent.Paper2.Archive.ActualTransport
