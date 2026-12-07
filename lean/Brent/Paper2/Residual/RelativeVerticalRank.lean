import Brent.Paper2.Residual.RelativeFixedFrame

/-! Final reduced vertical rank certificate. Only a one-by-one
graph pivot and a two-by-two even receiving block are evaluated.
No certificate for either of the unnecessary lower z entries is
required. -/
namespace Brent.Paper2.Residual.RelativeVerticalRank
open scoped BigOperators
open Nonlinear RegularAt
open RelativeJetArithmetic
open RelativeSourceSubstitution (K ctx)
open RelativeSourceJets (physicalJac)
open RelativeVerticalFirstRow
open RelativeEvenDerivative (lowerReplay lowerReplay_binding lowerReplay_certificate)
open RelativeGraphSource (referenceBase movingBase)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeFrame RelativeTransport RelativeFrameAt
noncomputable section

def transportedLowerAt :=
  matrix_mul ctx lowerRight_regular receiverLowerAt

theorem transportedLower_d (j : Fin 3) (hj : j≠0) :
    dmat j transportedLowerAt=dmat j receiverLowerAt := by
  unfold transportedLowerAt
  rw [dmat_mul,RelativeFixedFrame.lowerRight_d j hj]
  simp

theorem lower_entry (i : Fin 2) :
    slices 0 4 0 (Fin.castLE (by decide : 2≤8) i)=
      (lowerRight (lowerGraph referenceBase) movingUnit*
        lower (Receiving.aggregate actualSource actualInput 0)) 0
        (Fin.castLE (by decide : 2≤64) i) := by
  fin_cases i <;>
    simp [slices,actualFlat,transported,change_entry,entryIndex,stack,bottom,
      Fin.ofNat,hi]

theorem lower_observable (i : Fin 2) (j : Fin 3) (hj : j≠0) :
    physicalJac (Fin.succ i) j=
      dmat j (RelativeAggregateRegular.receiving_regular 0)
        0 (Fin.castLE (by decide : 2≤8) i) := by
  have he : physicalJac (Fin.succ i) j=
      d j (slices_regular 0 4 0 (Fin.castLE (by decide : 2≤8) i)) := by
    fin_cases i <;> rfl
  rw [he,d_congr j _ (transportedLowerAt 0 (Fin.castLE (by decide : 2≤64) i))
    (lower_entry i)]
  change dmat j transportedLowerAt 0 (Fin.castLE (by decide : 2≤64) i)=_
  rw [transportedLower_d j hj]
  apply d_congr
  fin_cases i <;> rfl

theorem actual_lower_binding (i k : Fin 2) :
    physicalJac (Fin.succ i) (Fin.succ k)=lowerReplay i k := by
  rw [lower_observable i _ (by simp),lowerReplay_binding]

def lowerMinorF : Matrix (Fin 2) (Fin 2) ActualAnchor.F :=
  fun i k => ActualAnchor.verticalMinorF (Fin.succ i) (Fin.succ k)

theorem lowerMinorF_nonzero : lowerMinorF.det≠0 := by decide

theorem lowerReplay_nonzero : lowerReplay.det≠0 := by
  letI : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
  exact RationalReduction.det_nonzero_of_binding lowerReplay lowerMinorF
    lowerReplay_certificate lowerMinorF_nonzero

theorem firstPivot_nonzero : firstPivot≠0 := by
  rw [firstPivot_eq_replay]
  intro hz
  have h := firstPivot_certificate.2
  rw [hz] at h
  have hz' : RationalReduction.red (p:=3943) (0:Rat)=0 := by decide
  rw [hz'] at h
  exact (by decide : (0:ActualAnchor.F)≠600) h

/-- Nonzero actual source Jacobian, independent of the compatibility
commutators. This is the rational rank statement, not merely an
isolated finite-field calculation. -/
theorem actual_vertical_nonzero : physicalJac.det≠0 := by
  rw [reduced_det]
  have hblock : physicalJac 1 1*physicalJac 2 2-
      physicalJac 1 2*physicalJac 2 1=lowerReplay.det := by
    rw [Matrix.det_fin_two]
    have h00 := actual_lower_binding 0 0
    have h01 := actual_lower_binding 0 1
    have h10 := actual_lower_binding 1 0
    have h11 := actual_lower_binding 1 1
    change physicalJac 1 1=lowerReplay 0 0 at h00
    change physicalJac 1 2=lowerReplay 0 1 at h01
    change physicalJac 2 1=lowerReplay 1 0 at h10
    change physicalJac 2 2=lowerReplay 1 1 at h11
    rw [h00,h01,h10,h11]
  rw [hblock]
  exact mul_ne_zero firstPivot_nonzero lowerReplay_nonzero

theorem actual_vertical_unit : IsUnit physicalJac.det :=
  actual_vertical_nonzero.isUnit

/-! This is exactly the verticalJac interface of RelativeSourceSections.
The compatibility proof enters only to identify the chart observables
with the physical entries, not to establish their rank. -/
variable (hc : ∀ g i k,
  Commute (Receiving.aggregate actualSource actualInput g i*
    Receiving.inv (RelativeCommuteTransport.oldReference g))
    (Receiving.aggregate actualSource actualInput g k*
      Receiving.inv (RelativeCommuteTransport.oldReference g)))

def chartVerticalJac : Matrix (Fin 3) (Fin 3) Rat :=
  fun i j => MvPowerSeries.coeff
    (Finsupp.single (Sum.inr j : RelativeAugmentedChart.Free) 1)
    (RelativeSourceSubstitution.hom (RelativeActualPair.actualPair hc)
      (let n := ActualAnchor.verticalRows i
       RelativePairChart.pair MvPowerSeries.C RelativeAugmentedChart.x 0
         (Fin.ofNat 8 (n.val/64)) (Fin.ofNat 8 (n.val/8)) (Fin.ofNat 8 n.val)))

theorem chartVerticalJac_eq : chartVerticalJac hc=physicalJac := by
  ext i j
  unfold chartVerticalJac
  rw [RelativeSourceJets.observation_pullback hc i]
  rfl

theorem chartVerticalJac_unit : IsUnit (chartVerticalJac hc).det := by
  rw [chartVerticalJac_eq]
  exact actual_vertical_unit


end
end Brent.Paper2.Residual.RelativeVerticalRank
