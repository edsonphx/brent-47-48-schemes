import Brent.Paper2.Nonlinear.CrossFirstOriginalMinorCertificate
import Brent.Paper2.Nonlinear.CrossFirstLowerOriginalMinorCertificate
import Brent.Paper2.Nonlinear.CrossSecondOriginalMinorCertificate
import Brent.Paper2.Nonlinear.CrossSecondLowerOriginalMinorCertificate

namespace Brent.Paper2.Nonlinear.CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

theorem minor_nonzero (o g : Fin 2) : (minor o g).det≠0 := by
  fin_cases o <;> fin_cases g
  · exact CrossFirstPackedWitness.original_minor_nonzero
  · exact CrossFirstLowerPackedWitness.original_minor_nonzero
  · exact CrossSecondPackedWitness.original_minor_nonzero
  · exact CrossSecondLowerPackedWitness.original_minor_nonzero

theorem kernel_zero (o g : Fin 2) (v : Fin 160 → F)
    (h : (operator o g).mulVec v=0) : v=0 := by
  have hm : (minor o g).mulVec v=0 := by
    funext i
    change (operator o g).mulVec v (selected i)=0
    exact congrFun h (selected i)
  exact Closure.mulVec_zero_of_unit_det _ (isUnit_iff_ne_zero.mpr (minor_nonzero o g)) v hm

end Brent.Paper2.Nonlinear.CrossRuling
