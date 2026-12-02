import Brent.Paper2.Archive.Transport.ScalarEncoding
import Brent.Paper2.Archive.Transport.DecompressionCore

/-! Original transport text access, using the shared exact scalar parser.
All decoder functions and the archive line order remain unchanged. -/
namespace Brent.Paper2.Archive.ActualTransport

def lines : Array (List Nat) := (split 10 raw.toList).toArray

end Brent.Paper2.Archive.ActualTransport
