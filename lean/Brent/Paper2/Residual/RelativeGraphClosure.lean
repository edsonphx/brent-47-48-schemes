import Brent.Paper2.Residual.RelativeSourceRank
import Brent.Paper2.Residual.RelativeParameter
import Brent.Paper2.Residual.RelativeReferenceLift
import Brent.Paper2.Residual.RelativePhysicalError
import Brent.Paper2.Residual.ClosureFromGraphFamilies
import Brent.Paper2.Spectral.FixedTransferFamily

/-! Specialize the exact rank-84 theorem to the actual completed
relative pivot hull. The geometric construction still has to
supply the physical group data, block identities and graph charts;
these fields are deliberately exposed, not postulated. -/
namespace Brent.Paper2.Residual.RelativeGraphClosure
open MvPowerSeries
open RelativeAugmentedChart (h total)
open RelativePivotHull (Hull HullVars)
open RelativeDivisor (CompatibleSource residual)
open ClosureFromGraphFamilies
open Spectral.GraphFamilyMembership (jac)

noncomputable abbrev parameter : Hull := RelativeParameter.parameter

theorem parameter_nonzero : parameter≠0 :=
  RelativeParameter.parameter_nonzero

theorem parameter_mark : constantCoeff parameter=0 :=
  RelativeParameter.parameter_mark

theorem reflect_unit (x : Hull) (hx : IsUnit (constantCoeff x)) :
    IsUnit x := isUnit_iff_constantCoeff.mpr hx

variable {K σ : Type} [Field K] [Algebra Rat K]
  [Fintype σ] [DecidableEq σ]

/-- The unresolved geometric construction is organized here by its
exact input to the previously proved all-orders closure theorem.
In particular no field asserts residual vanishing, the existence of
a membership matrix, or the invertibility of the residual minor. -/
structure PhysicalCharts (e : Fin 84 → Hull) where
  d : Fin 9 → PhysicalGroupPullback.Data Hull
  marks : ∀ g, PhysicalGroupPullback.AtMark constantCoeff g (d g)
  blocks : ∀ g, BlockEquations g (d g) parameter e
  F : Fin 9 → Fin 64 → Series σ Rat
  φ : Fin 9 → Series σ Rat →+* Hull
  mark : ∀ g, constantCoeff.comp (φ g)=constantCoeff
  physical : ∀ g i, φ g (F g i)=PhysicalGroupPullback.f (d g) i
  family : Fin 9 → Vars σ → MvPowerSeries σ K
  recover : Fin 9 → σ → Series σ K
  directions : Fin 9 → Matrix (Vars σ) (Fin 46) K
  centered : ∀ g i, constantCoeff (family g i)=0
  recovered : ∀ g i, subst (family g) (recover g i)=X i
  vanishes : ∀ g i, subst (family g) (liftF (K:=K) (F g) i)=0
  jacobian : ∀ g, jac (liftF (K:=K) (F g))*directions g=
    (Spectral.ActualRelativeMembership.selectedJac g).map (algebraMap Rat K)

/-- Once the genuine charts have been constructed, no residual
equations or determinant assumptions remain to be added: this
instantiates ClosureFromGraphFamilies at the actual hull. -/
theorem close_of_charts (e : Fin 84 → Hull)
    (he : ∀ i, residual i=parameter*e i)
    (c : PhysicalCharts (K:=K) (σ:=σ) e) :
    e=0 ∧ residual=0 :=
  close84 constantCoeff reflect_unit parameter parameter_nonzero
    parameter_mark residual e he c.d c.marks c.blocks c.F c.φ c.mark
    c.physical c.family c.recover c.directions c.centered c.recovered
    c.vanishes c.jacobian

/-- Full relative total identity and a nonzero transverse parameter,
conditional only on construction of the compatible source and all
nine physical graph charts. This implication is not the completed
unconditional Paper 2 theorem. -/
theorem total_of_charts (s : CompatibleSource)
    (construct : ∀ e : Fin 84 → Hull, (∀ i, residual i=parameter*e i) →
      (∀ i, constantCoeff (e i)=0) →
      Nonempty (PhysicalCharts (K:=K) (σ:=σ) e)) :
    residual=0 ∧ parameter≠0 ∧
      ∀ i : Fin 256, RelativeTarget.solution (total i)=
        RelativeTarget.solution (RelativeTarget.target i) := by
  obtain ⟨e,he⟩ := RelativeParameter.factor s
  obtain ⟨c⟩ := construct e he (RelativeNormal.divided_mark_zero e he)
  have hz := (close_of_charts e he c).2
  exact ⟨hz,parameter_nonzero,RelativePivotHull.all_total
    RelativeTarget.target RelativeTarget.target_mark RelativeTarget.target_normal hz⟩

end Brent.Paper2.Residual.RelativeGraphClosure
