import Brent.Paper2.Ambient.NormalCoefficients
import Brent.Paper2.Ambient.Elimination
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! The exact projected normal factorization is derived from the
source identity, and its unit minor from the first normal
coefficients. This replaces an assumed D by an existence theorem. -/
namespace Brent.Paper2.Ambient.NormalJacobian
open NormalSlice NormalCoefficients Closure MvPowerSeries

variable {k σ ν ι roots : Type} [Field k] [Fintype σ] [Fintype ν]
  [DecidableEq σ] [DecidableEq ν] [Fintype ι] [Fintype roots]

theorem exists_unit_normal_matrix
    (f : ι → MvPowerSeries (σ ⊕ ν) k)
    (P : Matrix ν ι (MvPowerSeries (σ ⊕ ν) k))
    (hslice : ∀ i, restrict (P.mulVec f i)=0)
    (hj : IsUnit (Matrix.of fun i j : ν =>
      coeff (Finsupp.single (Sum.inr j) 1) (P.mulVec f i))) :
    ∃ D : Matrix ν ν (MvPowerSeries (σ ⊕ ν) k),
      IsUnit D.det ∧ P.mulVec f=D.mulVec normal := by
  obtain ⟨D,hD⟩ := normal_division (P.mulVec f) hslice
  refine ⟨D,?_,hD.symm⟩
  apply isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,RingHom.mapMatrix_apply,constant_matrix _ D hD]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hj

noncomputable def ambientQuotient
    (f : ι → MvPowerSeries (σ ⊕ ν) k)
    (c : roots → MvPowerSeries σ k)
    (P : Matrix ν ι (MvPowerSeries (σ ⊕ ν) k))
    (hslice : ∀ i, restrict (P.mulVec f i)=0)
    (hj : IsUnit (Matrix.of fun i j : ν =>
      coeff (Finsupp.single (Sum.inr j) 1) (P.mulVec f i)))
    (hmap : (equationsIdeal f).map restrict=equationsIdeal c) :
    (MvPowerSeries (σ ⊕ ν) k ⧸ equationsIdeal f) ≃+*
      (MvPowerSeries σ k ⧸ equationsIdeal c) := by
  let h := exists_unit_normal_matrix f P hslice hj
  exact Elimination.eliminatedQuotient f c P (Classical.choose h)
    (Classical.choose_spec h).1 (Classical.choose_spec h).2 hmap

end Brent.Paper2.Ambient.NormalJacobian
