import Brent.Paper2.Nonlinear.OddRulingRank
import Brent.Paper2.Nonlinear.CrossRank

/-! A nonzero specialized minor proves coefficient injectivity in
any characteristic-zero field reached by an injective map from
the same coefficient ring. A lift of the operator entries, rather
than a lift of an integer rank receipt, is required. -/
namespace Brent.Paper2.Nonlinear.RankSpecialization
open scoped BigOperators

theorem kernel_of_specialized_minor {R K F : Type*}
    [CommRing R] [Field K] [Field F] {m n : Nat}
    (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (M : Matrix (Fin m) (Fin n) R) (rows : Fin n → Fin m)
    (hminor : ((M.submatrix rows id).map s).det≠0)
    (v : Fin n → K) (hv : (M.map j).mulVec v=0) : v=0 := by
  have hR : (M.submatrix rows id).det≠0 := by
    intro hz
    apply hminor
    rw [← RingHom.map_det, RingHom.mapMatrix_apply,hz,map_zero]
  have hK : ((M.submatrix rows id).map j).det≠0 := by
    intro hz
    apply hR
    apply hj
    rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply]
    exact hz
  have hm : ((M.submatrix rows id).map j).mulVec v=0 := by
    funext i
    exact congrFun hv (rows i)
  exact Closure.mulVec_zero_of_unit_det _ (isUnit_iff_ne_zero.mpr hK) _ hm

theorem odd_kernel {R K : Type*} [CommRing R] [Field K]
    (s : R →+* OddRuling.F) (j : R →+* K) (hj : Function.Injective j)
    (M : Matrix (Fin 1504) (Fin 448) R)
    (hs : M.map s=OddRuling.operator) (v : Fin 448 → K)
    (hv : (M.map j).mulVec v=0) : v=0 := by
  apply kernel_of_specialized_minor s j hj M OddRuling.selected _ v hv
  change ((M.map s).submatrix OddRuling.selected id).det≠0
  rw [hs]
  exact OddRuling.minor_nonzero

theorem cross_kernel {R K : Type*} [CommRing R] [Field K]
    (o g : Fin 2) (s : R →+* CrossRuling.F) (j : R →+* K)
    (hj : Function.Injective j) (M : Matrix (Fin 1008) (Fin 160) R)
    (hs : M.map s=CrossRuling.operator o g) (v : Fin 160 → K)
    (hv : (M.map j).mulVec v=0) : v=0 := by
  apply kernel_of_specialized_minor s j hj M CrossRuling.selected _ v hv
  change ((M.map s).submatrix CrossRuling.selected id).det≠0
  rw [hs]
  exact CrossRuling.minor_nonzero o g

end Brent.Paper2.Nonlinear.RankSpecialization
