import Brent.Paper2.JetCertificate.ReplayChecks.Group00
import Brent.Paper2.JetCertificate.ReplayChecks.Group01
import Brent.Paper2.JetCertificate.ReplayChecks.Group02
import Brent.Paper2.JetCertificate.ReplayChecks.Group03
import Brent.Paper2.JetCertificate.ReplayChecks.Group04
import Brent.Paper2.JetCertificate.ReplayChecks.Group05
import Brent.Paper2.JetCertificate.ReplayChecks.Group06
import Brent.Paper2.JetCertificate.ReplayChecks.Group07
import Brent.Paper2.JetCertificate.ReplayChecks.Group08
import Brent.Paper2.JetCertificate.ReplayChecks.Group09
import Brent.Paper2.JetCertificate.ReplayChecks.Group10
import Brent.Paper2.JetCertificate.ReplayChecks.Group11
import Brent.Paper2.JetCertificate.ReplayChecks.Group12
import Brent.Paper2.JetCertificate.ReplayChecks.Block156

namespace Brent.Paper2.JetCertificate

theorem checkedFullBlocks (b : Fin 156) (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 * b.val + i.val)) = true := by
  let g : Fin 13 := ⟨b.val / 12, by have := b.isLt; omega⟩
  let r : Fin 12 := ⟨b.val % 12, Nat.mod_lt _ (by decide)⟩
  have hb : b.val = 12 * g.val + r.val := by
    change b.val = 12 * (b.val / 12) + b.val % 12
    omega
  have hg : ∀ (g : Fin 13) (r : Fin 12),
      checkNode (Fin.ofNat 5005 (32 * (12 * g.val + r.val) + i.val)) = true := by
    intro g r
    fin_cases g
    · exact checkedGroup00 r i
    · exact checkedGroup01 r i
    · exact checkedGroup02 r i
    · exact checkedGroup03 r i
    · exact checkedGroup04 r i
    · exact checkedGroup05 r i
    · exact checkedGroup06 r i
    · exact checkedGroup07 r i
    · exact checkedGroup08 r i
    · exact checkedGroup09 r i
    · exact checkedGroup10 r i
    · exact checkedGroup11 r i
    · exact checkedGroup12 r i
  rw [hb]
  exact hg g r

/-- The 156 full 32-node blocks and final 13 nodes cover Fin 5005
exactly. The modulus in Fin.ofNat is proved inactive on each input. -/
theorem allNodesChecked (j : NodeIndex) : checkNode j = true := by
  have hjlt := j.isLt
  by_cases hj : j.val < 4992
  · let b : Fin 156 := ⟨j.val / 32, by omega⟩
    let i : Fin 32 := ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩
    have he : Fin.ofNat 5005 (32*b.val+i.val) = j := by
      apply Fin.ext
      change (32*(j.val/32)+j.val%32)%5005 = j.val
      have he' : 32*(j.val/32)+j.val%32 = j.val := by omega
      rw [he', Nat.mod_eq_of_lt hjlt]
    exact he ▸ checkedFullBlocks b i
  · let i : Fin 13 := ⟨j.val-4992, by omega⟩
    have he : Fin.ofNat 5005 (4992+i.val) = j := by
      apply Fin.ext
      change (4992+(j.val-4992))%5005 = j.val
      have he' : 4992+(j.val-4992) = j.val := by omega
      rw [he', Nat.mod_eq_of_lt hjlt]
    exact he ▸ checkedBlock156 i

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.allNodesChecked
