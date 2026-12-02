import Brent.Paper2.Closure

/-! A specialized nonzero minor detects the kernel through an injective
characteristic-zero embedding. The theorem is independent of numerical
rank certificates and retains its original namespace and statement. -/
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
    change (s.mapMatrix (M.submatrix rows id)).det=0
    rw [← RingHom.map_det,hz,map_zero]
  have hK : ((M.submatrix rows id).map j).det≠0 := by
    change (j.mapMatrix (M.submatrix rows id)).det≠0
    rw [← RingHom.map_det]
    intro hz
    apply hR
    exact hj (hz.trans (map_zero j).symm)
  have hm : ((M.submatrix rows id).map j).mulVec v=0 := by
    funext i
    exact congrFun hv (rows i)
  exact Closure.mulVec_zero_of_unit_det _ (isUnit_iff_ne_zero.mpr hK) _ hm

end Brent.Paper2.Nonlinear.RankSpecialization
