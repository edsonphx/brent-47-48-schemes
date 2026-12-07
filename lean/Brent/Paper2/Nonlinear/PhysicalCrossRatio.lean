import Brent.Paper2.Nonlinear.FiniteBoundaryCrossReduction
import Brent.Paper2.Nonlinear.SingularPhysicalResolvent

/-! The original physical cross ratio extends over singular Q. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalCrossRatio
open PhysicalSource SourceAlternating ActualNumerators
open PhysicalReference (refR)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original mixed cross ratio does not require Q to be invertible.
On its singular locus both cubic coefficients vanish individually. -/
theorem mixed_ratio (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical ≠ 0)
    (hS : (S s v).det ≠ 0) (l m : K) (h : Fin 2)
    (hd : (D s.base.physical 1).det ≠ 0)
    (hc : cgDen s.base.physical ≠ 0) (hr : s.base.r ≠ 0)
    (hR : (refR s.base l).det ≠ 0)
    (hLl : (ActualAffineInverse.Lfull s.base l).det ≠ 0)
    (hLm : ((refR s.base m).transpose * Om s.base.physical).det ≠ 0)
    (hl : (shift (X s.base) l).det ≠ 0)
    (hm : (shift (X s.base) m).det ≠ 0)
    (ha : mixLeft s l m 0≠0) (hb : mixRight s l m 0≠0)
    (i j : Fin 8) :
    (crossCoeff s v l m h i j).ccd*mixRight s l m 0=
      (crossCoeff s v l m h i j).cdd*mixLeft s l m 0 := by
  by_cases hQ : (Q s.base).det≠0
  · exact FiniteBoundaryCrossReduction.cross_mixed_ratio s v u hδ hS l m h
      hd hc hr hR hLl hLm hQ hl hm ha hb i j
  · have hz := SingularPhysicalResolvent.cross_cubic_zero s v u hd hc hr
      (not_ne_iff.mp hQ) l m h i j
    rw [hz.2.1,hz.2.2.1,zero_mul,zero_mul]

end Brent.Paper2.Nonlinear.Receiving.PhysicalCrossRatio
