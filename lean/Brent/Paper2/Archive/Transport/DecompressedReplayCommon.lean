import Brent.Paper2.Archive.Transport.ChunkedDecompression
import Brent.Paper2.Archive.Transport.DecompressedByteData
import Brent.Paper2.Archive.KernelReflexivity
import Brent.Paper2.Archive.BoundedIterationComposition

/-! Shared composition for exact replay of the original transport output. -/
namespace Brent.Paper2.Archive.ActualTransport.DecompressedByteCertificate
open BoundedIteration

def outputStep : ChunkedDecompression.State → ForInStep ChunkedDecompression.State :=
  ChunkedDecompression.step 12263 ByteCertificate.blockRead

theorem outputStep_stops (s t : ChunkedDecompression.State)
    (h : outputStep s = .done t) : outputStep t = .done t :=
  ChunkedDecompression.step_done_fixed 12263 ByteCertificate.blockRead s t h

theorem advance_remaining (first rest : Nat) (s t : ChunkedDecompression.State)
    (h : run outputStep first s = t) :
    run outputStep (first + rest) s = run outputStep rest t :=
  (run_add outputStep outputStep_stops first rest s).trans
    (congrArg (run outputStep rest) h)

end Brent.Paper2.Archive.ActualTransport.DecompressedByteCertificate
