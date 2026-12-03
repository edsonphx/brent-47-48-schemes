import Brent.Paper2.Residual.RelativeJetArithmetic

/-! The first row of the vertical Jacobian can be evaluated without
any derivative of the receiving map. The receiver has zero upper
slices before transport; the upper-right correction has zero
residue. Only the derivative of the even graph block contributes.

This reduces the remaining rank check to a two-by-two lower
minor in the u and a directions. -/
namespace Brent.Paper2.Residual.RelativeVerticalFirstRow
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativeJetArithmetic
open RelativeSourceSubstitution (Source K ctx)
open RelativeSourceJets (first jet physicalJac observation)
open RelativeGraphSource (referenceBase movingBase reference_marked moving_marked
  referenceSeries movingZ movingY)
open RelativeFrame RelativeTransport
open RelativeFrameAt
open RelativeReceivingRoot (actualSource actualInput)
noncomputable section

local notation "b₀" => Receiving.anchorBase

def zDirection (j : Fin 3) : Rat := if j=0 then 1 else 0

theorem refZ_d (j : Fin 3) : d j reference_marked.z=0 := by
  rw [d_of_series j (referenceSeries 4)]
  exact RelativeSourceJets.baseMap_first j _

theorem refY_d (j : Fin 3) : d j reference_marked.y=0 := by
  rw [d_of_series j (referenceSeries 5)]
  exact RelativeSourceJets.baseMap_first j _

theorem movZ_d (j : Fin 3) : d j moving_marked.z=zDirection j := by
  rw [d_of_series j movingZ]
  exact congrArg (fun x : DualNumber Rat => x.snd)
    (RelativeSourceJets.movingZ_jet j)

theorem movY_d (j : Fin 3) :
    d j moving_marked.y=(3995/10563 : Rat)*zDirection j := by
  rw [d_of_series j movingY]
  exact RelativeSourceJets.movingY_first j

def graphRow : Fin 4 → Rat := fun k =>
  if k.val<2 then
    MarkedGraph.rawP b₀.A b₀.T b₀.c 0 (Fin.ofNat 2 k.val)+
    (3995/10563 : Rat)*MarkedGraph.rawQ b₀.A b₀.T 0 (Fin.ofNat 2 k.val)
  else 0

def graphDifferenceAt :
    MatAt ctx (graphMatrix movingBase-graphMatrix referenceBase)
      (graphMatrix b₀-graphMatrix b₀) :=
  matrix_sub ctx (graphMatrix_regular movingBase moving_marked)
    (graphMatrix_regular referenceBase reference_marked)

/-- The first even row is exactly linear in the two graph differences,
since both bases share A,T and the full-field modulus c. -/
theorem even_difference (k : Fin 2) :
    OriginalTotal.graphEven movingBase.A movingBase.T movingBase.c
      movingBase.z movingBase.y 0 k-
    OriginalTotal.graphEven referenceBase.A referenceBase.T referenceBase.c
      referenceBase.z referenceBase.y 0 k=
    (movingBase.z-referenceBase.z)*
      MarkedGraph.rawP movingBase.A movingBase.T movingBase.c 0 k+
    (movingBase.y-referenceBase.y)*
      MarkedGraph.rawQ movingBase.A movingBase.T 0 k := by
  have hA : referenceBase.A=movingBase.A := rfl
  have hT : referenceBase.T=movingBase.T := rfl
  simp only [OriginalTotal.graphEven,hA,hT,RelativeGraphSource.same_modulus,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem graph_row_d (j : Fin 3) (k : Fin 4) :
    dmat j graphDifferenceAt 0 k=zDirection j*graphRow k := by
  by_cases hk : k.val<2
  · let l := Fin.ofNat 2 k.val
    have hP := rawP_regular movingBase moving_marked 0 l
    have hQ := rawQ_regular movingBase moving_marked 0 l
    have hz := RegularAt.sub ctx moving_marked.z reference_marked.z
    have hy := RegularAt.sub ctx moving_marked.y reference_marked.y
    have h := RegularAt.add ctx (RegularAt.mul ctx hz hP)
      (RegularAt.mul ctx hy hQ)
    have he : (graphMatrix movingBase-graphMatrix referenceBase) 0 k=
      (movingBase.z-referenceBase.z)*MarkedGraph.rawP movingBase.A movingBase.T movingBase.c 0 l+
      (movingBase.y-referenceBase.y)*MarkedGraph.rawQ movingBase.A movingBase.T 0 l := by
      have hkl : k.val/2=0 := by omega
      simpa [graphMatrix,OriginalTotal.graph,Matrix.sub_apply,hkl,l]
        using even_difference l
    change d j (graphDifferenceAt 0 k)=_
    rw [d_congr j _ h he,d_add,d_mul,d_mul,d_sub,d_sub,
      movZ_d,refZ_d,movY_d,refY_d]
    simp [graphRow,hk,l]
    ring
  · have he : (graphMatrix movingBase-graphMatrix referenceBase) 0 k=0 := by
      have hkl : k.val/2≠0 := by omega
      simp [graphMatrix,OriginalTotal.graph,Matrix.sub_apply,hkl,Ne.symm hkl]
    change d j (graphDifferenceAt 0 k)=_
    rw [d_congr j _ (RegularAt.zero ctx) he,d_zero]
    simp [graphRow,hk]

def upperMixAt := upperRight_regular

/-- Only the marked inverse appears in the derivative of upperMix. -/
theorem upper_mix_d (j : Fin 3) :
    dmat j upperMixAt=
      dmat j graphDifferenceAt*(↑anchorUnit⁻¹ : RelativeFrame.M (K:=Rat)) := by
  have he := dmat_congr j upperMixAt
    (matrix_mul ctx graphDifferenceAt movingInverse_regular) rfl
  rw [he,dmat_mul]
  simp

def receiverLowerAt :
    MatAt ctx (lower (Receiving.aggregate actualSource actualInput 0))
      (lower (Receiving.aggregate Receiving.anchorSource Receiving.anchorInput 0)) :=
  fun i k => RelativeAggregateRegular.aggregate_regular 0 (hi i) _ _

def upperReceiverAt := matrix_mul ctx upperMixAt receiverLowerAt

theorem receiver_upper_entry :
    slices 0 0 0 0=
      (upperRight (graphMatrix referenceBase) (graphMatrix movingBase) movingUnit*
        lower (Receiving.aggregate actualSource actualInput 0)) 0 0 := by
  change actualFlat 0 0 (entryIndex 0 0)=_
  have he : entryIndex 0 0=0 := rfl
  rw [he]
  unfold actualFlat transported
  rw [change_entry]
  simp only [show (0:Fin 8)≠6 by decide,if_false,stack,
    show (0:Fin 8).val<4 by decide,if_true,Fin.ofNat]
  rw [receiver_upper_zero]
  simp [top]

theorem physicalJac_first_row (j : Fin 3) :
    physicalJac 0 j=
      (dmat j graphDifferenceAt*(↑anchorUnit⁻¹ : RelativeFrame.M (K:=Rat))*
        lower (Receiving.aggregate Receiving.anchorSource Receiving.anchorInput 0)) 0 0 := by
  change d j (slices_regular 0 0 0 0)=_
  rw [d_congr j _ (upperReceiverAt 0 0) receiver_upper_entry]
  change dmat j upperReceiverAt 0 0=_
  rw [show dmat j upperReceiverAt=
      dmat j upperMixAt*lower (Receiving.aggregate Receiving.anchorSource
        Receiving.anchorInput 0) from dmat_mul_zero_left j upperMixAt receiverLowerAt,
    upper_mix_d]

def firstPivot : Rat :=
  ∑ k : Fin 4, graphRow k*
    ((↑anchorUnit⁻¹ : RelativeFrame.M (K:=Rat))*
      lower (Receiving.aggregate Receiving.anchorSource Receiving.anchorInput 0)) k 0

theorem physicalJac_first_formula (j : Fin 3) :
    physicalJac 0 j=zDirection j*firstPivot := by
  rw [physicalJac_first_row,Matrix.mul_assoc,Matrix.mul_apply,firstPivot,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [graph_row_d]
  ring

theorem first_row_offdiag (j : Fin 3) (hj : j≠0) : physicalJac 0 j=0 := by
  rw [physicalJac_first_formula]
  simp [zDirection,hj]

theorem first_row_pivot : physicalJac 0 0=firstPivot := by
  simp [physicalJac_first_formula,zDirection]

/-- The executable rational inverse is used here instead of the
noncomputable unit chosen to implement the transport. -/
def firstPivotReplay : Rat :=
  ∑ k : Fin 4, graphRow k*
    (Receiving.inv (lowerGraph b₀)*
      lower (Receiving.aggregate Receiving.anchorSource Receiving.anchorInput 0)) k 0

theorem firstPivot_eq_replay : firstPivot=firstPivotReplay := by
  have he : Receiving.inv (lowerGraph b₀)=
      (↑anchorUnit⁻¹ : RelativeFrame.M (K:=Rat)) := by
    apply Receiving.inv_of_left
    rw [← anchorUnit_val,Units.inv_mul]
  rw [firstPivot,firstPivotReplay,he]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem firstPivot_certificate :
    RationalReduction.good (p:=3943) firstPivotReplay ∧
      RationalReduction.red (p:=3943) firstPivotReplay=(600 : ActualAnchor.F) := by
  unfold RationalReduction.good
  decide +kernel

theorem first_row_binding : ∀ j : Fin 3,
    RationalReduction.good (p:=3943) (physicalJac 0 j) ∧
      RationalReduction.red (p:=3943) (physicalJac 0 j)=ActualAnchor.verticalMinorF 0 j := by
  intro j
  fin_cases j
  · rw [first_row_pivot,firstPivot_eq_replay]
    exact firstPivot_certificate
  · rw [first_row_offdiag _ (by decide)]
    unfold RationalReduction.good
    decide
  · rw [first_row_offdiag _ (by decide)]
    unfold RationalReduction.good
    decide

/-- The first vertical row is eliminated exactly. Only four entries
of the lower two-by-two block need to be computed for nonsingularity;
the z-derivatives in the last two rows are irrelevant to rank. -/
theorem reduced_det :
    physicalJac.det=firstPivot*
      (physicalJac 1 1*physicalJac 2 2-physicalJac 1 2*physicalJac 2 1) := by
  rw [Matrix.det_fin_three,first_row_pivot,
    first_row_offdiag 1 (by decide),first_row_offdiag 2 (by decide)]
  ring

end
end Brent.Paper2.Residual.RelativeVerticalFirstRow
