import Brent.Paper2.Residual.ActualTargetSpanDescent
import Brent.Paper2.Residual.RelativeChartAssembly
import Brent.Paper2.Residual.RelativeVerticalRank
import Brent.Paper2.Nonlinear.ActualDonorCompatibility

/-! Actual rank-84 assembly. All physical-group matrices, marks,
block equations, gradings, target commutators and target word spans
are constructed from the single actual common-total residual vector.
Only the nonlinear aggregate source compatibility is used to obtain
the compatible divisor; no external vertical or spectral hypothesis
is passed to the closure theorem. -/
namespace Brent.Paper2.Residual.ActualPhysicalClosure
open scoped BigOperators
open MvPowerSeries Spectral
open RelativePivotHull (Hull)
open RelativeSourceSections (AggregateCompatible actualCompatible actualCompatible_binding)
open ActualGroupReferences (M PType)
open RationalAnchor (I)
open RelativeMovingFamily (liftBase gamma)
noncomputable section

abbrev L := AlgebraicClosure Rat
abbrev Series := RelativeMovingFamily.S (K:=L)

theorem even_gamma (A : M Hull) (h : RelativeSpectralCoordinates.Graded 0 A) :
    gamma (K:=L)*(A.map (liftBase (K:=L)))=
      (A.map (liftBase (K:=L)))*gamma (K:=L) := by
  ext i j
  have hz := h i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gamma,VaryingTransferRecovery.gamma,VaryingTransferRecovery.mat,
      VaryingTransferRecovery.liftScalar,RationalAnchor.grading,
      Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ,
      Matrix.map_apply] at hz ⊢ <;>
    simp_all

theorem odd_gamma (A : M Hull) (h : RelativeSpectralCoordinates.Graded 1 A) :
    gamma (K:=L)*(A.map (liftBase (K:=L)))=
      -((A.map (liftBase (K:=L)))*gamma (K:=L)) := by
  ext i j
  have hz := h i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gamma,VaryingTransferRecovery.gamma,VaryingTransferRecovery.mat,
      VaryingTransferRecovery.liftScalar,RationalAnchor.grading,
      Matrix.mul_apply,Matrix.diagonal_apply,Fin.sum_univ_succ,
      Matrix.map_apply,Matrix.neg_apply] at hz ⊢ <;>
    simp_all

variable (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)

def groups (g : Fin 9) : PhysicalGroupPullback.Data Hull :=
  ActualGroupData.data P hP s hs e he g

theorem charts :
    Nonempty (RelativeGraphClosure.PhysicalCharts
      (K:=L) (σ:=RelativeSpectralAmbient.Source) e) := by
  let d := groups P hP s hs e he
  have hm : ∀ g, PhysicalGroupPullback.AtMark constantCoeff g (d g) :=
    ActualGroupData.marks P hP s hs e he
  have hab : ∀ g,Commute (d g).a (d g).b :=
    fun g => ActualTargetSpanDescent.A_commute P s hs e he g 1 2
  have hac : ∀ g,Commute (d g).a (d g).c :=
    fun g => ActualTargetSpanDescent.A_commute P s hs e he g 1 3
  have hbc : ∀ g,Commute (d g).b (d g).c :=
    fun g => ActualTargetSpanDescent.A_commute P s hs e he g 2 3
  apply RelativeChartAssembly.exists_chart e d hm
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

/-- The physical rank-84 conclusion, with no external spectral chart
or vertical Jacobian supplied. This statement is in the actual
ten-variable relative hull, not an alternative parameter space. -/
theorem close : e=0 ∧ RelativeDivisor.residual=0 := by
  obtain ⟨c⟩ := charts P hP s hs e he
  exact RelativeGraphClosure.close_of_charts e he c

/-- The upstream source compatibility is the remaining input of
the principal/receiving-algebra branch. The seven synchronized
vertical modules provide the actual source differential internally. -/
theorem actual_total (hc : AggregateCompatible) :
    RelativeDivisor.residual=0 ∧ RelativeParameter.parameter≠0 ∧
      (∀ i : Fin 256, RelativeTarget.solution (RelativeAugmentedChart.total i)=
        RelativeTarget.solution (RelativeTarget.target i)) ∧
      RelativeTarget.solution RelativeAugmentedChart.h≠0 := by
  let P := RelativeActualPair.actualPair hc
  let s := actualCompatible hc
  have hP : P.T=RelativeFrameAt.slices := rfl
  have hs : s.a=RelativeSourceSubstitution.a P := actualCompatible_binding hc
  have h := RelativeGraphClosure.total_of_charts
    (K:=L) (σ:=RelativeSpectralAmbient.Source) s
    (fun e he _ => charts P hP s hs e he)
  exact ⟨h.1,h.2.1,h.2.2,RelativeDivisor.transverse_nonzero⟩

/-- The complementary donor half of source compatibility is supplied by
development contributor's actual physical donor theorem. The receiver half is not assumed
for this theorem. -/
theorem actual_donor_compatible (i j : Fin 8) :
    Commute
      (Nonlinear.Receiving.aggregate RelativeReceivingRoot.actualSource
        RelativeReceivingRoot.actualInput 1 i *
        Nonlinear.Receiving.inv (RelativeCommuteTransport.oldReference 1))
      (Nonlinear.Receiving.aggregate RelativeReceivingRoot.actualSource
        RelativeReceivingRoot.actualInput 1 j *
        Nonlinear.Receiving.inv (RelativeCommuteTransport.oldReference 1)) := by
  exact Nonlinear.Receiving.ActualDonorCompatibility.complementary_commute
    RelativeReceivingRoot.actualSource RelativeReceivingRoot.actualInput
    (ActualReflectedTarget.graphOpen RelativeGraphSource.movingBase
      RelativeGraphSource.moving_marked)
    (ActualDonorWordSpan.delta_nonzero RelativeGraphSource.movingBase
      RelativeGraphSource.moving_marked)
    RelativeActualPair.S_det_nonzero i j

/-- Only the actual receiving aggregate commutator remains upstream. -/
def ReceivingCompatible : Prop :=
  ∀ (i j : Fin 8),
    Commute
      (Nonlinear.Receiving.aggregate RelativeReceivingRoot.actualSource
        RelativeReceivingRoot.actualInput 0 i *
        Nonlinear.Receiving.inv (RelativeCommuteTransport.oldReference 0))
      (Nonlinear.Receiving.aggregate RelativeReceivingRoot.actualSource
        RelativeReceivingRoot.actualInput 0 j *
        Nonlinear.Receiving.inv (RelativeCommuteTransport.oldReference 0))

theorem aggregate_compatible_of_receiving (hr : ReceivingCompatible) :
    AggregateCompatible := by
  intro g i j
  fin_cases g
  · exact hr i j
  · exact actual_donor_compatible i j

theorem actual_total_of_receiving (hr : ReceivingCompatible) :
    RelativeDivisor.residual=0 ∧ RelativeParameter.parameter≠0 ∧
      (∀ i : Fin 256, RelativeTarget.solution (RelativeAugmentedChart.total i)=
        RelativeTarget.solution (RelativeTarget.target i)) ∧
      RelativeTarget.solution RelativeAugmentedChart.h≠0 :=
  actual_total (aggregate_compatible_of_receiving hr)

end
end Brent.Paper2.Residual.ActualPhysicalClosure
