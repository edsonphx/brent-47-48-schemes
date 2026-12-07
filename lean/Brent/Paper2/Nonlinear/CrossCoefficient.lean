import Brent.Paper2.Nonlinear.CrossCoefficientCore
import Brent.Paper2.Nonlinear.RankSpecialization

/-! Archived specialization of the original cross coefficient operator.
The symbolic definitions are independently available in CrossCoefficientCore;
all existing names and the finite rank interface are retained here. -/
namespace Brent.Paper2.Nonlinear.CrossCoefficient

open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

open CrossRuling (F)

def witness (o g : Fin 2) : Data F :=
  ⟨fun i =>
    let s := CrossRuling.sample o g i
    ⟨s.K,s.P,s.Q,s.q,s.c,s.d⟩,
    SmallDet.det4 (CrossRuling.block (CrossRuling.leftRef o).r g),
    SmallDet.det4 (CrossRuling.block (CrossRuling.rightRef o).r g),
    CrossRuling.ell o/CrossRuling.A,CrossRuling.mu o/CrossRuling.A⟩

/-- All 1008 rows, not only the selected minor, agree with the
existing executable rank certificate. -/
theorem witness_operator (o g : Fin 2) :
    operator (witness o g)=CrossRuling.operator o g := by
  rfl

/-- Generic coefficient injectivity, once the actual reference data
have been lifted and specialized entrywise. -/
theorem kernel_zero {K : Type*} [Field K]
    (o g : Fin 2) (s : R →+* F) (j : R →+* K)
    (hj : Function.Injective j) (d : Data R)
    (hd : mapData s d=witness o g) (v : Fin 160 → K)
    (hv : (operator (mapData j d)).mulVec v=0) : v=0 := by
  apply RankSpecialization.cross_kernel o g s j hj (operator d) _ v
  · rw [operator_map,hd,witness_operator]
  · rwa [operator_map]

end Brent.Paper2.Nonlinear.CrossCoefficient
