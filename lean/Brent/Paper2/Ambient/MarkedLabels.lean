import Brent.Paper2.CoreData.Chart
import Brent.Paper2.Data
import Mathlib.Tactic

/-! The 16 core labels from families.py GROUPS, in increasing
zero-based ambient order. The cyclic core-mode convention is
(u,v,w) -> (v,w,u) in the original ordered Brent decomposition. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding

def labels : Fin 16 → Term48 := ![3,8,11,14,16,18,21,24,27,31,33,34,37,39,43,47]

theorem labels_injective : Function.Injective labels := by decide

def labelEmb : Fin 16 ↪ Term48 := ⟨labels,labels_injective⟩

def scale0 : Fin 16 → Rat := ![1/2,1,-1,-1/2,-1/2,1,1,-1,1,-1,1/2,1,1/2,1/2,1/2,1/2]
def scale1 : Fin 16 → Rat := ![2,1,1,4,2,-1,-1,1,-1,1,2,-1,-4,2,-4,4]
def scale2 : Fin 16 → Rat := ![1,1,-1,-1/2,-1,-1,-1,-1,-1,-1,1,-1,-1/2,1,-1/2,1/2]

theorem scale_product : ∀ s : Fin 16, scale0 s*scale1 s*scale2 s=1 := by
  intro s
  fin_cases s <;> norm_num [scale0, scale1, scale2]

theorem scales_nonzero : ∀ s : Fin 16,
    scale0 s≠0 ∧ scale1 s≠0 ∧ scale2 s≠0 := by
  intro s
  fin_cases s <;> norm_num [scale0, scale1, scale2]

def entry (a : Fin 16) : MatEntry := ((Fin.ofNat 4 (a.val/4)),Fin.ofNat 4 a.val)

def entryEquiv : MatEntry ≃ Fin 16 := finProdFinEquiv

theorem entry_inverse (a : Fin 16) : entryEquiv.symm a=entry a := by
  fin_cases a <;> decide

end Brent.Paper2.Ambient.MarkedEmbedding
