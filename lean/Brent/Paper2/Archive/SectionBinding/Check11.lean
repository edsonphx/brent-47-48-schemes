import Brent.Paper2.Archive.SectionBinding.Data
namespace Brent.Paper2.Archive.SectionBinding
open SparseRat TransportCheck

def idx11 (i : Fin 16) : Fin 512 := ⟨176+i.val,by omega⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem block11 : ∀ i : Fin 16,
    check (error (ActualTransport.decode (idx11 i)))=true := by decide +kernel

end Brent.Paper2.Archive.SectionBinding
