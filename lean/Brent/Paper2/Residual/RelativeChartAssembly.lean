import Brent.Paper2.Residual.RelativeMovingChart
import Brent.Paper2.Residual.RelativeGraphClosure

/-! Assemble the actual moving-family construction into the closure
interface. No independent family, recovery, substitution, or Jacobian
certificate is supplied by the caller. The remaining inputs are
the physical block identities and the actual target word spans. -/
namespace Brent.Paper2.Residual.RelativeChartAssembly
open MvPowerSeries Spectral
open RelativePivotHull (Hull)
open RelativeSpectralAmbient (Source Vars)
open RelativeMovingFamily (liftBase gamma S)
open RelativeSpectralCoordinates (Graded)
open PhysicalGroupPullback (Data AtMark)
open ClosureFromGraphFamilies (BlockEquations)
noncomputable section

theorem exists_chart
    (e : Fin 84 → Hull)
    (d : Fin 9 → Data Hull)
    (marks : ∀ g, AtMark constantCoeff g (d g))
    (blocks : ∀ g, BlockEquations g (d g) RelativeParameter.parameter e)
    (hab : ∀ g, Commute (d g).a (d g).b)
    (hac : ∀ g, Commute (d g).a (d g).c)
    (hbc : ∀ g, Commute (d g).b (d g).c)
    (hpa : ∀ g, gamma*( (d g).a.map (liftBase (K:=AlgebraicClosure Rat)))=
      ((d g).a.map liftBase)*gamma)
    (hpb : ∀ g, gamma*((d g).b.map (liftBase (K:=AlgebraicClosure Rat)))=
      -((d g).b.map liftBase)*gamma)
    (hpc : ∀ g, gamma*((d g).c.map (liftBase (K:=AlgebraicClosure Rat)))=
      -((d g).c.map liftBase)*gamma)
    (hX : ∀ g, Graded 1 (d g).X)
    (hZ : ∀ g, Graded 0 (d g).Z)
    (hspan : ∀ g, ∃ v : Fin 3 → S (K:=AlgebraicClosure Rat),
      ∃ L : Matrix (Fin 3) (Fin 2) (S (K:=AlgebraicClosure Rat)),
      let a := (d g).a.map (liftBase (K:=AlgebraicClosure Rat))
      let b := (d g).b.map (liftBase (K:=AlgebraicClosure Rat))
      let c := (d g).c.map (liftBase (K:=AlgebraicClosure Rat))
      (FormalTargetPlane.base a c).mulVec v=FormalTargetPlane.rhs a ∧
      FormalTargetPlane.base a c*L=FormalTargetPlane.extra b c) :
    Nonempty (RelativeGraphClosure.PhysicalCharts
      (K:=AlgebraicClosure Rat) (σ:=Source) e) := by
  classical
  let K := AlgebraicClosure Rat
  have hfamily (g : Fin 9) :
      ∃ family : Vars → S (K:=K),
        ∃ recover : Source → RelativeMovingFamily.A (K:=K),
        (∀ i,constantCoeff (family i)=0) ∧
        (∀ i,subst family (recover i)=X i) ∧
        (∀ i,subst family (ClosureFromGraphFamilies.liftF (K:=K)
          (RelativeSpectralAmbient.F g (d g)) i)=0) := by
    obtain ⟨t,ht,ha,hb,hc,hg,hv₀,hv₁⟩ :=
      RelativeMovingFamily.target (K:=K) g (d g) (marks g)
        (hab g) (hac g) (hbc g) (hpa g) (hpb g) (hpc g) (hspan g)
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq
      (-algebraMap Rat K (RationalAnchor.eta g)) (n:=2) (by decide)
    obtain ⟨l,hl⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap Rat K (MarkedJointOperators.lambdaSq g)) (n:=2) (by decide)
    obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap Rat K (MarkedJointOperators.muSq g)) (n:=2) (by decide)
    exact RelativeMovingChart.family_exists g (d g) (marks g) t ht
      ha hb hc hg hv₀ hv₁ r l m
      (by simpa only [pow_two] using hr)
      (by simpa only [pow_two] using hl)
      (by simpa only [pow_two] using hm)
  choose family recover hcenter hrecovered hvanishes using hfamily
  exact ⟨{
    d := d
    marks := marks
    blocks := blocks
    F := fun g => RelativeSpectralAmbient.F g (d g)
    φ := fun g => RelativeSpectralAmbient.phi g (d g) (marks g)
    mark := fun g => RelativeSpectralAmbient.phi_mark g (d g) (marks g)
    physical := fun g i => RelativeSpectralAmbient.physical g (d g)
      (marks g) (hX g) (hZ g) i
    family := family
    recover := recover
    directions := fun _ => RelativeSpectralAmbient.directions K
    centered := hcenter
    recovered := hrecovered
    vanishes := hvanishes
    jacobian := fun g => RelativeSpectralAmbient.jacobian (K:=K) g (d g) (marks g)
  }⟩

end
end Brent.Paper2.Residual.RelativeChartAssembly
