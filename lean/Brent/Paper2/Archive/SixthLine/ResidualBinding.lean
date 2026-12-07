import Brent.Paper2.Archive.SixthLine.Inverse

/-! Bind the formal substitution to the actual six-base normalized
core residuals. Both anchors and all 352 free factor coordinates
are compared; equality of ideals follows from the off-shell flow. -/
namespace Brent.Paper2.Archive.SixthLine
open AmbientChart AmbientChart.Differential AmbientChart.FormalSource
open SparseRat TransportCheck
open scoped BigOperators

theorem q_X (j : Source) : q (MvPowerSeries.X (Sum.inl j))=MvPowerSeries.X j := by
  exact MvPowerSeries.killCompl_X _ j

theorem q_C (r : Rat) : q (MvPowerSeries.C r)=MvPowerSeries.C r := by
  exact MvPowerSeries.killCompl_C _ _

theorem base_binding (j : Fin 6) :
    substitution (q (base j))=flow.x j := by
  rw [base,map_add,map_one,q_X,substitution_X,coordinates_base]
  ring

theorem eval_binding :
    substitution.comp (q.comp AmbientChart.FormalSource.evaluation)=
      QRingTransportFlow.evaluation ratMap flow.x := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,AmbientChart.FormalSource.evaluation,
      QRingTransportFlow.evaluation,MvPolynomial.eval₂Hom_C,q_C,substitution_C]
    rfl
  · intro i
    simp only [RingHom.comp_apply,AmbientChart.FormalSource.evaluation,
      QRingTransportFlow.evaluation,MvPolynomial.eval₂Hom_X']
    exact base_binding i

theorem value_binding (p : Poly) :
    substitution (q (AmbientChart.FormalSource.value p))=
      QRingTransportFlow.value ratMap flow.x p :=
  DFunLike.congr_fun eval_binding (denote p)

theorem target_binding (e : Equation) :
    substitution (q (AmbientChart.FormalSource.target e))=
      QRingTransportRestore.target ActualTransport.actual ratMap flow.x e := by
  let d := ActualTransport.actual
  let D := QRingTransportFlow.value ratMap flow.x (d.tensorDen e)
  have hu : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (target_units e)
  have h := congrArg (fun w => substitution (q w))
    (AmbientChart.FormalSource.target_fraction e)
  simp only [map_mul,value_binding] at h
  apply cancel_unit hu
  change D*substitution (q (AmbientChart.FormalSource.target e))=_
  rw [h]
  unfold QRingTransportRestore.target
  change QRingTransportFlow.value ratMap flow.x (d.tensorNum e)=
    D*(QRingTransportFlow.value ratMap flow.x (d.tensorNum e)*
      Brent.Paper2.Ambient.QSeriesRational.unitInv D)
  rw [mul_left_comm,Brent.Paper2.Ambient.QSeriesRational.mul_unitInv _ (target_units e),mul_one]

theorem core_binding (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    substitution (q (core s m i))=flow.z (s,m,i) := by
  unfold core
  simp only [map_add,map_sum,apply_ite q,apply_ite substitution,map_zero,
    q_C,q_X,substitution_C,substitution_X]
  by_cases hf : ∃ j : Fin 352,freeSlot j=(s,m,i)
  · obtain ⟨j,hj⟩ := hf
    rw [Finset.sum_eq_single j]
    · rw [if_pos hj,coordinates_core,hj]
      ring
    · intro k _ hk
      have hn : freeSlot k≠(s,m,i) := fun hh => hk (free_injective (hh.trans hj.symm))
      simp [hn]
    · simp
  · have hn (j : Fin 352) : freeSlot j≠(s,m,i) := fun h => hf ⟨j,h⟩
    simp only [hn,if_false,Finset.sum_const_zero,add_zero]
    have h := (not_congr (free_coverage s m i)).mp hf
    push_neg at h
    obtain ⟨hm,hi⟩ := h
    subst i
    fin_cases m
    · exact (flow.anchor0 s).symm
    · exact (flow.anchor1 s).symm
    · exact (hm rfl).elim

theorem residual_binding (e : Equation) :
    substitution (q (c0 e))=
      QRingTransportFactors.tensor flow.z e-
        QRingTransportRestore.target ActualTransport.actual ratMap flow.x e := by
  simp [c0,coreError,coreAggregate,QRingTransportFactors.tensor,map_sum,map_mul,
    core_binding,target_binding]

theorem ideal_binding :
    (Closure.equationsIdeal (q ∘ c0)).map substitution=
      Closure.equationsIdeal (fun e => PowerSeries.C (initialResidual flow.x e)) := by
  rw [Ambient.SliceIdeal.map_equations]
  have h : substitution ∘ (q ∘ c0)=fun e =>
      QRingTransportFactors.tensor flow.z e-
        QRingTransportRestore.target ActualTransport.actual ratMap flow.x e :=
    funext residual_binding
  rw [h]
  exact flow.ideal

/-- Six-base anchored core formal ring is the five-base residual
presentation with one formal transport variable adjoined (as an
explicit iterated-series quotient). The 141 free symmetry variables
remain among the reduced variables. -/
noncomputable def sixthLineEquiv :
    (MvPowerSeries Source Rat ⧸ Closure.equationsIdeal (q ∘ c0)) ≃+*
      (Iterated ⧸ Closure.equationsIdeal (fun e => PowerSeries.C (initialResidual flow.x e))) :=
  Ideal.quotientEquiv _ _ coordinateEquiv ideal_binding.symm

noncomputable def ambientToSlice :
    (AmbientSeries ⧸ Closure.equationsIdeal rawError) ≃+*
      (Iterated ⧸ Closure.equationsIdeal (fun e => PowerSeries.C (initialResidual flow.x e))) :=
  ambientFormalEquiv.trans sixthLineEquiv

end Brent.Paper2.Archive.SixthLine
