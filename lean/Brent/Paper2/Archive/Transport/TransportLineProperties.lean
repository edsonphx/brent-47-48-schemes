import Brent.Paper2.Archive.Transport.TransportLineData
import Brent.Paper2.Archive.KernelReflexivity

/-! Exact parser properties of the explicit transport line witnesses. -/
namespace Brent.Paper2.Archive.ActualTransport.TransportLineData
open TextSerialization

private theorem fields_nonempty : fields ≠ [] := by
  decide +kernel

theorem split_bytes : split 10 bytes = lineList :=
  split_join fields fields_nonempty

private theorem fields_length : fields.length = 981 := by
  kernel_rfl

theorem lineList_length : lineList.length = 981 :=
  (List.length_map (as := fields) Field.bytes).trans fields_length

end Brent.Paper2.Archive.ActualTransport.TransportLineData
