import Brent.Paper2.DPS48Closure
import Brent.Paper2.Residual.RelativeChartAssembly

/-! Strengthen the existing graph assembly interface: retain equality
of the constructed chart data with the original nine physical groups.
The prior Nonempty result hides this equality in the construction.
The new publication statements therefore cannot be discharged with
unrelated zero equations or a different error column. No large
certificate, source table or production import is modified. -/

namespace Brent.Paper2.Residual.RelativeChartAssembly
open MvPowerSeries Spectral
open RelativePivotHull (Hull)
open RelativeSpectralAmbient (Source Vars)
open RelativeMovingFamily (liftBase gamma S)
open RelativeSpectralCoordinates (Graded)
open PhysicalGroupPullback (Data AtMark)
open ClosureFromGraphFamilies (BlockEquations)
noncomputable section

theorem exists_chart_bound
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
    ∃ c : RelativeGraphClosure.PhysicalCharts
      (K:=AlgebraicClosure Rat) (σ:=Source) e, c.d = d := by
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
  },rfl⟩

end
end Brent.Paper2.Residual.RelativeChartAssembly

namespace Brent.Paper2.Residual.ActualPhysicalClosure
open MvPowerSeries Spectral
open RelativePivotHull (Hull)
open ActualGroupReferences (M PType)
open RationalAnchor (I)
open RelativeMovingFamily (liftBase gamma)
noncomputable section

variable (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)

theorem charts_bound :
    ∃ c : RelativeGraphClosure.PhysicalCharts
      (K:=L) (σ:=RelativeSpectralAmbient.Source) e,
      c.d = groups P hP s hs e he := by
  let d := groups P hP s hs e he
  have hm : ∀ g, PhysicalGroupPullback.AtMark constantCoeff g (d g) :=
    ActualGroupData.marks P hP s hs e he
  have hab : ∀ g,Commute (d g).a (d g).b :=
    fun g => ActualTargetSpanDescent.A_commute P s hs e he g 1 2
  have hac : ∀ g,Commute (d g).a (d g).c :=
    fun g => ActualTargetSpanDescent.A_commute P s hs e he g 1 3
  have hbc : ∀ g,Commute (d g).b (d g).c :=
    fun g => ActualTargetSpanDescent.A_commute P s hs e he g 2 3
  apply RelativeChartAssembly.exists_chart_bound e d hm
  · intro g
    exact ActualAggregateCommutation.blocks P hP s hs e he g
      (hab g) (hac g) (hbc g)
  · exact hab
  · exact hac
  · exact hbc
  · intro g
    exact even_gamma _ (ActualGroupGrading.A_grade s e he g 1)
  · intro g
    exact odd_gamma _ (ActualGroupGrading.A_grade s e he g 2)
  · intro g
    exact odd_gamma _ (ActualGroupGrading.A_grade s e he g 3)
  · intro g
    exact ActualGroupGrading.X_grade P hP s hs g
  · intro g
    exact ActualGroupGrading.Z_grade P hP s hs g
  · intro g
    exact ActualTargetSpanDescent.formal_span P s hs e he g



end
end Brent.Paper2.Residual.ActualPhysicalClosure

namespace Brent.Paper2.Residual.PublicationRelativeGroups
open MvPowerSeries Spectral
open scoped BigOperators
open RelativePivotHull (Hull)
open RelativeParameter (parameter)
open PhysicalGroupPullback (Data)
open RationalAnchor (spectralRows moving group)
open ActualGroupReferences (PType)
noncomputable section

/-- The actual compatible source, using the principal theorem's
proved upstream receiving compatibility. -/
def compatibility : RelativeSourceSections.AggregateCompatible :=
  ActualPhysicalClosure.aggregate_compatible_of_receiving
    Brent.Paper2.dps48_receiving_compatible

def P : PType := RelativeActualPair.actualPair compatibility
theorem P_binding : P.T=RelativeFrameAt.slices := rfl

def source : RelativeDivisor.CompatibleSource :=
  RelativeSourceSections.actualCompatible compatibility

theorem source_binding : source.a=RelativeSourceSubstitution.a P :=
  RelativeSourceSections.actualCompatible_binding compatibility

/-- The common divided error is chosen from scheme-theoretic
divisibility, before using the rank-84 elimination. -/
def error : Fin 84 → Hull := Classical.choose (RelativeParameter.factor source)
theorem error_binding : ∀ i, RelativeDivisor.residual i=parameter*error i :=
  Classical.choose_spec (RelativeParameter.factor source)
theorem error_mark : ∀ i, constantCoeff (error i)=0 :=
  RelativeNormal.divided_mark_zero error error_binding

def physicalData (g : Fin 9) : Data Hull :=
  ActualPhysicalClosure.groups P P_binding source source_binding error error_binding g

theorem physicalData_marks (g : Fin 9) :
    PhysicalGroupPullback.AtMark constantCoeff g (physicalData g) :=
  ActualGroupData.marks P P_binding source source_binding error error_binding g

/-- The regular references are the original R,S,Y matrices in the
same completed hull. Their inverses are justified by marked units. -/
theorem reference_units (g : Fin 9) :
    IsUnit (ActualGroupReferences.R P P_binding source source_binding g 0) ∧
      IsUnit (ActualGroupReferences.rawS source g 0) ∧
      IsUnit (ActualGroupReferences.rawY source g 0) :=
  ⟨ActualGroupReferences.R_unit P P_binding source source_binding g,
    ActualGroupReferences.S_unit source g, ActualGroupReferences.Y_unit source g⟩

theorem moving_reference_divided (g : Fin 9) (hg : moving g=true) (k : Fin 4) :
    ActualGroupReferences.rawR source g k=parameter •
      ActualGroupReferences.movingR P P_binding source source_binding g k :=
  ActualGroupReferences.movingR_binding P P_binding source source_binding g hg k

theorem moving_reference_mark (g : Fin 9) (hg : moving g=true) (k : Fin 4) :
    (ActualGroupReferences.movingR P P_binding source source_binding g k).map constantCoeff =
      RationalAnchor.regularReceiver g k :=
  ActualGroupReferences.movingR_mark P P_binding source source_binding g hg k

/-- The alternate groups divide exactly the first four columns,
with the regular reference remaining in the same completed ring. -/
theorem alternate_reference_binding (g : Fin 9)
    (hg : RationalAnchor.mode g=1 ∨ RationalAnchor.mode g=2) (k : Fin 4) :
    RelativeAlternateReferences.regular P P_binding source source_binding g hg k *
      Matrix.diagonal RelativeReferenceLift.columnScale =
      RelativeAlternateReferences.raw g k *
        RelativeAlternateReferences.columnFrame source :=
  RelativeAlternateReferences.regular_binding P P_binding source source_binding g hg k

theorem reference_mark (g : Fin 9) (k : Fin 4) :
    (ActualGroupReferences.R P P_binding source source_binding g k).map constantCoeff =
      RationalAnchor.regularReceiver g k :=
  ActualGroupReferences.R_mark P P_binding source source_binding g k

theorem spectral_pivots_units (g : Fin 9) :
    IsUnit (RationalAnchor.pivot (group g)).det :=
  (RationalAnchor.pivot_nonzero g).isUnit

abbrev Chart := RelativeGraphClosure.PhysicalCharts
    (K:=AlgebraicClosure Rat) (σ:=RelativeSpectralAmbient.Source) error

def chart : Chart :=
  Classical.choose (ActualPhysicalClosure.charts_bound
    P P_binding source source_binding error error_binding)

theorem chart_data : chart.d = physicalData :=
  Classical.choose_spec (ActualPhysicalClosure.charts_bound
    P P_binding source source_binding error error_binding)

def H (g : Fin 9) : Matrix (Fin 64) (Fin 84) Hull :=
  PhysicalGroupPullback.H g (physicalData g) parameter error

theorem H_mark (g : Fin 9) : (H g).map constantCoeff=RationalAnchor.H g (group g) :=
  PhysicalCoefficientMark.H_mark constantCoeff g (physicalData g)
    (physicalData_marks g) parameter RelativeParameter.parameter_mark error

/-- Item 52: exact full error expansion, including the correct mixed
scale in the moving groups, for the actual group coefficients. -/
theorem exact_error_expansion (g : Fin 9) (i : Fin 64) :
    PhysicalGroupPullback.f (physicalData g) i =
      MixedStack.scaleFor parameter moving g * (H g).mulVec error i := by
  have eqs := chart.blocks g
  rw [chart_data] at eqs
  exact PhysicalGroupPullback.pullback g (physicalData g) parameter
    RelativeParameter.parameter_nonzero error eqs.ab eqs.ac eqs.bc
    eqs.Cact eqs.Cbinding eqs.first eqs.second i

theorem physical_membership (g : Fin 9) :
    ∃ L : Matrix (Fin 64) (Fin 46) Hull,
      (∀ i, PhysicalGroupPullback.f (physicalData g) i =
        L.mulVec (fun j => PhysicalGroupPullback.f (physicalData g) (spectralRows j)) i) ∧
      L.map constantCoeff=ActualRelativeMembership.markedL g := by
  obtain ⟨L,hL,hm⟩ := ClosureFromGraphFamilies.membership g (chart.F g)
    (chart.family g) (chart.recover g) (chart.directions g)
    (chart.centered g) (chart.recovered g) (chart.vanishes g) (chart.jacobian g)
  refine ⟨L.map (chart.φ g),?_,?_⟩
  · intro i
    have h := congrArg (chart.φ g) (hL i)
    have hp (i : Fin 64) :
        chart.φ g (chart.F g i)=PhysicalGroupPullback.f (physicalData g) i := by
      rw [chart.physical,chart_data]
    simpa [Matrix.mulVec,dotProduct,Matrix.map_apply,
      Function.comp_apply,map_sum,map_mul,hp] using h
  · ext i j
    change constantCoeff (chart.φ g (L i j))=_
    rw [show constantCoeff (chart.φ g (L i j))=constantCoeff (L i j)
      from DFunLike.congr_fun (chart.mark g) _]
    exact congrFun (congrFun hm i) j

/-- Item 51: all 64 equations lie in the ideal generated by the
selected 46 in each actual group. The marked membership matrix is
also retained by physical_membership. -/
theorem relative_ideal_membership (g : Fin 9) (i : Fin 64) :
    PhysicalGroupPullback.f (physicalData g) i ∈
      Closure.equationsIdeal (fun j : Fin 46 =>
        PhysicalGroupPullback.f (physicalData g) (spectralRows j)) := by
  obtain ⟨L,hL,_⟩ := physical_membership g
  rw [hL i,Matrix.mulVec,dotProduct]
  exact Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (Closure.mem_equationsIdeal _ j)

/-- The full rank-84 stack is obtained from exactly those same H
and L matrices, not a separate selection of coefficients. -/
theorem actual_stack_unit :
    ∃ L : Fin 9 → Matrix (Fin 64) (Fin 46) Hull,
      (∀ g i, PhysicalGroupPullback.f (physicalData g) i =
        (L g).mulVec (fun j => PhysicalGroupPullback.f (physicalData g) (spectralRows j)) i) ∧
      (∀ g, (L g).map constantCoeff=ActualRelativeMembership.markedL g) ∧
      IsUnit ((RelativeClosure.stack H L (fun _ => spectralRows)).submatrix
        ActualRelativeClosure.stackRows id).det := by
  choose L hL hm using physical_membership
  exact ⟨L,hL,hm,ActualRelativeClosure.stack_unit constantCoeff
    RelativeGraphClosure.reflect_unit H L H_mark hm⟩

theorem shared_error_zero : error=0 ∧ RelativeDivisor.residual=0 := by
  obtain ⟨L,hL,_,hu⟩ := actual_stack_unit
  exact MixedStack.close parameter RelativeParameter.parameter_nonzero moving
    RelativeDivisor.residual error (fun g => PhysicalGroupPullback.f (physicalData g))
    H L (fun _ => spectralRows) ActualRelativeClosure.stackRows
    error_binding exact_error_expansion hL hu


/-- The packed elimination closes the entire physical tensor,
including the structural-zero coordinates omitted by packing. -/
theorem full_tensor_closure (k : RationalAnchor.I) :
    RelativeActualTensor.pair 0 k+RelativeActualTensor.pair 1 k=
      RelativeActualTensor.target k :=
  RelativeActualTensor.total_of_residual_zero shared_error_zero.2 k

theorem group_scales (g : Fin 9) :
    MixedStack.scaleFor parameter moving g =
      if g=1 ∨ g=2 then 1 else parameter := by
  have h : ∀ j : Fin 9, moving j=true ↔ j=1 ∨ j=2 := by decide
  by_cases hg : moving g=true
  · simp [MixedStack.scaleFor,hg,(h g).mp hg]
  · have hn : ¬ (g=1 ∨ g=2) := fun h' => hg ((h g).mpr h')
    simp [MixedStack.scaleFor,hg,hn]

end
end Brent.Paper2.Residual.PublicationRelativeGroups
