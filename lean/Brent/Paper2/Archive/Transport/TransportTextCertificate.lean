import Brent.Paper2.Archive.Transport.DecompressedByteCertificate
import Brent.Paper2.Archive.Transport.TransportLineProperties

/-! Exact text-field binding for the original decoded transport archive. -/
namespace Brent.Paper2.Archive.ActualTransport.TransportTextCertificate

set_option maxRecDepth 65536 in
private theorem serialized_bytes :
    DecompressedByteCertificate.state415.1.toList.reverse = TransportLineData.bytes := by
  kernel_rfl

private theorem toList_buffer_array (xs : List Nat) : xs.toArray.toList = xs :=
  List.toList_toArray

theorem raw_toList : raw.toList = TransportLineData.bytes :=
  (congrArg Array.toList DecompressedByteCertificate.raw_eq_bytes).trans
    ((toList_buffer_array DecompressedByteCertificate.state415.1.toList.reverse).trans
      serialized_bytes)

theorem lines_eq : lines = TransportLineData.lineList.toArray :=
  (congrArg (fun xs : List Nat => (split 10 xs).toArray) raw_toList).trans
    (congrArg List.toArray TransportLineData.split_bytes)

theorem line_count : lines.size = 981 :=
  (congrArg Array.size lines_eq).trans
    ((List.size_toArray (as := TransportLineData.lineList)).trans
      TransportLineData.lineList_length)

end Brent.Paper2.Archive.ActualTransport.TransportTextCertificate
