import Brent.Paper2.Archive.Transport.DecompressionReader
import Brent.Paper2.Archive.Transport.ByteAccess

/-! The original transport output with certified bounded access to the
original compressed bytes. No decompression or payload definition changes. -/

namespace Brent.Paper2.Archive.ActualTransport.DecompressionReader

theorem raw_eq_output : raw = output 12263 ByteCertificate.blockRead := by
  have h : raw = output ByteCertificate.decodedBytes.size
      (fun i => ByteCertificate.decodedBytes.getD i 0) :=
    (congrArg decompress ByteCertificate.decode64_payload_eq).trans
      (output_original ByteCertificate.decodedBytes).symm
  exact h.trans
    ((congrArg (fun size => output size
        (fun i => ByteCertificate.decodedBytes.getD i 0))
      ByteCertificate.decodedBytes_size).trans
      (congrArg (output 12263) (funext ByteCertificate.decodedBytes_getD)))

theorem raw_eq_bounded_output :
    raw = outputBounded 12263 ByteCertificate.blockRead :=
  raw_eq_output.trans (output_eq_bounded 12263 ByteCertificate.blockRead)

end Brent.Paper2.Archive.ActualTransport.DecompressionReader
