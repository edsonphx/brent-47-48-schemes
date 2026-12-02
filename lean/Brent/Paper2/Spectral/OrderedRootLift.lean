import Brent.Paper2.Spectral.AdicRoot
import Brent.Paper2.Spectral.SplitRoots

/-! All roots of a monic polynomial with a specified split simple
marked reduction lift together, with the same labels. The lifted
differences are units; the characteristic polynomial then splits
identically, not merely to finite jet order. -/
namespace Brent.Paper2.Spectral.OrderedRootLift
open MvPowerSeries Polynomial RootPolynomial AdicNewton AdicRoot

variable {σ k I : Type} [Field k] [Fintype σ]
  [Fintype I] [DecidableEq I]

theorem lift_ordered (p : Polynomial (Series σ k)) (μ : I → k)
    (hμ : Function.Injective μ)
    (hmark : p.map MvPowerSeries.constantCoeff = split μ)
    (hm : p.Monic) (hdegree : p.natDegree=Fintype.card I) :
    ∃ roots : I → Series σ k,
      (∀ i, MvPowerSeries.constantCoeff (roots i)=μ i) ∧
      (∀ i j, i≠j → IsUnit (roots i-roots j)) ∧
      p=split roots := by
  classical
  have hsep : ∀ i j, i≠j → IsUnit (μ i-μ j) := by
    intro i j hij
    exact (sub_ne_zero.mpr (fun h => hij (hμ h))).isUnit
  have hlift : ∀ i, ∃ x : Series σ k, p.eval x=0 ∧ MvPowerSeries.constantCoeff x=μ i := by
    intro i
    let a : Series σ k := MvPowerSeries.C (μ i)
    have ha : MvPowerSeries.constantCoeff a=μ i := by simp [a]
    have hz : MvPowerSeries.constantCoeff (p.eval a)=0 := by
      rw [← Polynomial.eval_map_apply,ha,hmark,← omitted_factor μ i]
      simp
    have hd : IsUnit (MvPowerSeries.constantCoeff (p.derivative.eval a)) := by
      rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,ha,hmark]
      exact SplitRoots.simple_root μ hsep i
    obtain ⟨x,hx,hxa⟩ := lift_simple_root p a hz hd
    exact ⟨x,hx,hxa.trans ha⟩
  choose roots hr hroots using hlift
  have hdiff : ∀ i j, i≠j → IsUnit (roots i-roots j) := by
    intro i j hij
    apply isUnit_iff_constantCoeff.mpr
    rw [map_sub,hroots i,hroots j]
    exact hsep i j hij
  exact ⟨roots,hroots,hdiff,SplitRoots.eq_split p roots hm hdegree hdiff hr⟩

end Brent.Paper2.Spectral.OrderedRootLift
