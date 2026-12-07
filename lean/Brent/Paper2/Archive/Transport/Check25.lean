import Brent.Paper2.Archive.Transport.SourceReader
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def blockIndex25 (i : Fin 16) : Fin 512 := ⟨400+i.val,by omega⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensorSourceBlock25 : ∀ i : Fin 16,
    check (tensorError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex25 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensorBlock25 : ∀ i : Fin 16,
    check (tensorError actual (decode (blockIndex25 i)))=true := by
  intro i
  exact (congrArg (fun d => check (tensorError d (decode (blockIndex25 i))))
    SourceReader.actual_eq_reader).trans (tensorSourceBlock25 i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem transportSourceBlock25 : ∀ i : Fin 16,
    check (transportError
      (SourceReader.fromReader (fun j => TransportLineData.lineList.getD j []))
      (decode (blockIndex25 i)))=true := by
  intro i
  fin_cases i <;> kernel_rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem transportBlock25 : ∀ i : Fin 16,
    check (transportError actual (decode (blockIndex25 i)))=true := by
  intro i
  exact (congrArg (fun d => check (transportError d (decode (blockIndex25 i))))
    SourceReader.actual_eq_reader).trans (transportSourceBlock25 i)
end Brent.Paper2.Archive.ActualTransport
