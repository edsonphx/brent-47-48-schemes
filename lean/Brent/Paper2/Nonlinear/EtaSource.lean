import Brent.Paper2.Nonlinear.EtaCorrectionValue
import Brent.Paper2.Nonlinear.ReceivingMap

/-! The original physical source with its exact archived correction. -/
namespace Brent.Paper2.Nonlinear.Receiving.EtaArchive
variable {K : Type*} [Field K]

def actualSource (b : GraphBase K) : Source K := ⟨b,correction b⟩

end Brent.Paper2.Nonlinear.Receiving.EtaArchive
