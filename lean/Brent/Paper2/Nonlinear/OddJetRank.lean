import Brent.Paper2.Nonlinear.OddJetRank0
import Brent.Paper2.Nonlinear.OddJetRank1
import Brent.Paper2.Nonlinear.RankSpecialization

namespace Brent.Paper2.Nonlinear.OddJet
open CrossRuling (F M)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

theorem minor_nonzero (o : Fin 2) : (minor o).det≠0 := by
  fin_cases o
  · exact minor_nonzero0
  · exact minor_nonzero1

theorem kernel_zero (o : Fin 2) (v : Fin 448 → F)
    (h : (operator o).mulVec v=0) : v=0 := by
  have hm : (minor o).mulVec v=0 := by
    funext i
    change (operator o).mulVec v (selected i)=0
    exact congrFun h (selected i)
  exact Closure.mulVec_zero_of_unit_det _ (isUnit_iff_ne_zero.mpr (minor_nonzero o)) v hm

theorem generic_kernel {R K : Type*} [CommRing R] [Field K]
    (o : Fin 2) (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (M : Matrix (Fin 1536) (Fin 448) R)
    (hs : M.map s=operator o) (v : Fin 448 → K)
    (hv : (M.map j).mulVec v=0) : v=0 := by
  apply RankSpecialization.kernel_of_specialized_minor s j hj M selected _ v hv
  change ((M.map s).submatrix selected id).det≠0
  rw [hs]
  exact minor_nonzero o

end Brent.Paper2.Nonlinear.OddJet
