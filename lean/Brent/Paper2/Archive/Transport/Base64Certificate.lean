import Brent.Paper2.Archive.Transport.Base64Size
import Brent.Paper2.Archive.Transport.Characters

/-! The original transport payload has 12,263 decoded bytes. The exact
character witnesses provide its nonpadding count; the universal bit-residue
identity proves the size without evaluating the byte array. -/

namespace Brent.Paper2.Archive.ActualTransport.Base64Certificate

theorem encoded_size : (decode64 payload).size = 12263 := by
  have hc : (payload.toList.filter (fun c => c != '=')).length = 16351 :=
    Characters.payload_nonpadding_count
  exact (Base64Evaluation.decode64_size payload).trans
    (congrArg (fun n : Nat => 6 * n / 8) hc)

end Brent.Paper2.Archive.ActualTransport.Base64Certificate
