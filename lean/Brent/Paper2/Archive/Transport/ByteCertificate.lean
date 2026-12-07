import Brent.Paper2.Archive.Transport.Base64Concatenation
import Brent.Paper2.Archive.Transport.Base64Block0
import Brent.Paper2.Archive.Transport.Base64Block1
import Brent.Paper2.Archive.Transport.Base64Block2
import Brent.Paper2.Archive.Transport.Base64Block3
import Brent.Paper2.Archive.Transport.Base64Block4
import Brent.Paper2.Archive.Transport.Base64Block5
import Brent.Paper2.Archive.Transport.Base64Block6
import Brent.Paper2.Archive.Transport.Base64Block7

/-! The exact compressed bytes of the original transport payload. Each block
is linked to its unchanged source string by a complete decoder-state theorem;
state composition retains all residual bits at the block boundaries. -/

namespace Brent.Paper2.Archive.ActualTransport.ByteCertificate

def decodedList : List Nat :=
  bytes0 ++ bytes1 ++ bytes2 ++ bytes3 ++ bytes4 ++ bytes5 ++ bytes6 ++ bytes7

def decodedBytes : Array Nat := decodedList.toArray

theorem payload_state :
    payload.toList.foldl Base64Evaluation.reverseStep ([],0,0) =
      (decodedList.reverse,2,0) := by
  have hp : payload.toList = packed0.toList ++ packed1.toList ++ packed2.toList ++ packed3.toList ++ packed4.toList ++ packed5.toList ++ packed6.toList ++ packed7.toList := by
    simp only [payload, String.toList_append]
  have h0 := packed0_state
  have h1 := Base64Evaluation.combine_bytes
    (cs := packed0.toList) (ds := packed1.toList)
    (bs := bytes0) (bt := bytes1) (n := 0) (x := 0)
    h0 packed1_state
  have h2 := Base64Evaluation.combine_bytes
    (cs := packed0.toList ++ packed1.toList) (ds := packed2.toList)
    (bs := bytes0 ++ bytes1) (bt := bytes2) (n := 0) (x := 0)
    h1 packed2_state
  have h3 := Base64Evaluation.combine_bytes
    (cs := packed0.toList ++ packed1.toList ++ packed2.toList) (ds := packed3.toList)
    (bs := bytes0 ++ bytes1 ++ bytes2) (bt := bytes3) (n := 0) (x := 0)
    h2 packed3_state
  have h4 := Base64Evaluation.combine_bytes
    (cs := packed0.toList ++ packed1.toList ++ packed2.toList ++ packed3.toList) (ds := packed4.toList)
    (bs := bytes0 ++ bytes1 ++ bytes2 ++ bytes3) (bt := bytes4) (n := 0) (x := 0)
    h3 packed4_state
  have h5 := Base64Evaluation.combine_bytes
    (cs := packed0.toList ++ packed1.toList ++ packed2.toList ++ packed3.toList ++ packed4.toList) (ds := packed5.toList)
    (bs := bytes0 ++ bytes1 ++ bytes2 ++ bytes3 ++ bytes4) (bt := bytes5) (n := 0) (x := 0)
    h4 packed5_state
  have h6 := Base64Evaluation.combine_bytes
    (cs := packed0.toList ++ packed1.toList ++ packed2.toList ++ packed3.toList ++ packed4.toList ++ packed5.toList) (ds := packed6.toList)
    (bs := bytes0 ++ bytes1 ++ bytes2 ++ bytes3 ++ bytes4 ++ bytes5) (bt := bytes6) (n := 0) (x := 0)
    h5 packed6_state
  have h7 := Base64Evaluation.combine_bytes
    (cs := packed0.toList ++ packed1.toList ++ packed2.toList ++ packed3.toList ++ packed4.toList ++ packed5.toList ++ packed6.toList) (ds := packed7.toList)
    (bs := bytes0 ++ bytes1 ++ bytes2 ++ bytes3 ++ bytes4 ++ bytes5 ++ bytes6) (bt := bytes7) (n := 2) (x := 0)
    h6 packed7_state
  exact (congrArg (fun chars : List Char =>
    chars.foldl Base64Evaluation.reverseStep ([],0,0)) hp).trans h7

theorem decode64_payload_eq : decode64 payload = decodedBytes :=
  (Base64Evaluation.decode64_eq_chars payload).trans
    (Base64Evaluation.decodeChars_of_state payload_state)

end Brent.Paper2.Archive.ActualTransport.ByteCertificate
