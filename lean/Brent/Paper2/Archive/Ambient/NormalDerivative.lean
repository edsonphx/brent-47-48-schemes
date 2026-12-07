import Brent.Paper2.Archive.Ambient.NormalProjection

/-! Identify the first coefficients of the actual normal equations
with the actual selected normal minor. The computation is performed
by product rules, not by evaluating an arbitrary chart at a point. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential TransportCheck SeriesJets
open scoped BigOperators

theorem extended_first_delta (l : Normal) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inr l : Params) (extended s m i)=
      if s=slotTerm (normalRows l) ∧ m=slotMode (normalRows l) ∧
        i=slotEntry (normalRows l) then 1 else 0 := by
  rw [extended_normal,complement,standard]
  have he : normalRows l=slot s m i ↔
      s=slotTerm (normalRows l) ∧ m=slotMode (normalRows l) ∧
        i=slotEntry (normalRows l) := by
    constructor
    · intro h
      rw [h,slot_term,slot_mode,slot_entry]
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨hs,hm,hi⟩
      rw [hs,hm,hi,slot_roundtrip]
  rw [he]

theorem first_triple (l : Params) (a b c : S) :
    first l (a*b*c)=
      first l a*constantCoeff b*constantCoeff c+
      constantCoeff a*first l b*constantCoeff c+
      constantCoeff a*constantCoeff b*first l c := by
  rw [first_mul,first_mul,map_mul]
  ring

theorem residual_normal (l : Normal) (i : Large) :
    first (Sum.inr l : Params) (F i)=
      factorVariation (normalRows l) 0 i.1*
      factorVariation (normalRows l) 1 i.2.1*
      factorVariation (normalRows l) 2 i.2.2 := by
  simp only [F,first,map_sub,map_sum]
  change (∑ s : Fin 48,first (Sum.inr l : Params)
      (extended s 0 i.1*extended s 1 i.2.1*extended s 2 i.2.2))-
      first (Sum.inr l : Params) (value (tensorEntry i.1 i.2.1 i.2.2))=_
  rw [value_normal,sub_zero]
  rw [Finset.sum_eq_single (slotTerm (normalRows l))]
  · have hm : slotMode (normalRows l)=0 ∨ slotMode (normalRows l)=1 ∨
        slotMode (normalRows l)=2 := by
      generalize slotMode (normalRows l)=m
      fin_cases m <;> simp
    rw [first_triple]
    simp only [extended_mark,extended_first_delta, true_and]
    rcases hm with h|h|h <;> simp [factorVariation,h] <;> ring
  · intro s _ hs
    rw [first_triple]
    simp [extended_first_delta,hs]
  · simp

theorem embed_normal (l : Normal) (i : Large) (e : Equation) :
    first (Sum.inr l : Params) (embedTensor v i e)=0 := by
  unfold embedTensor
  rw [first_triple]
  simp only [v,fraction_normal _ _ _ (embDen_mark _)]
  ring

theorem embed_mark (i : Large) (e : Equation) :
    constantCoeff (embedTensor v i e)=embedTensor vMark i e := by
  simp [embedTensor,v,fraction_mark,vMark]

theorem first_projection (j l : Normal) :
    first (Sum.inr l : Params) (projection j)=normalQ (normalRows l) (normalCols j) := by
  simp only [projection,first,map_sub,map_sum]
  change first (Sum.inr l : Params) (F (selectedEquation j))-
    (∑ e : Equation,first (Sum.inr l : Params)
      (embedTensor v (selectedEquation j) e*F (pivotTensor e)))=_
  rw [residual_normal]
  have hterm (e : Equation) :
      first (Sum.inr l : Params) (embedTensor v (selectedEquation j) e*F (pivotTensor e))=
      embedTensor vMark (selectedEquation j) e*
        (factorVariation (normalRows l) 0 (pivots 0 e.1)*
         factorVariation (normalRows l) 1 (pivots 1 e.2.1)*
         factorVariation (normalRows l) 2 (pivots 2 e.2.2)) := by
    rw [first_mul,embed_normal,embed_mark,residual_normal]
    simp [pivotTensor]
  simp_rw [hterm]
  rw [project_rank_one]
  rfl

end Brent.Paper2.Archive.AmbientChart.FormalSource
