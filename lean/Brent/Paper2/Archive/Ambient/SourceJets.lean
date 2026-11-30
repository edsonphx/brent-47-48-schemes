import Brent.Paper2.Archive.Ambient.NormalJets
import Brent.Paper2.Archive.Ambient.PolynomialJets

/-! All 358 nonsymmetry source directions are derived from the
actual rational chart. The remaining 141 are the symmetry directions
and vanish on the unacted source. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries SparseRat TransportCheck Differential SeriesJets
open scoped BigOperators

def symParam (j : Fin 141) : Source := ⟨j.val,by omega⟩

theorem baseIndex_inj : Function.Injective baseIndex := by
  intro i j h; apply Fin.ext; have hh := congrArg Fin.val h
  simp [baseIndex] at hh; omega

theorem coreIndex_inj : Function.Injective coreIndex := by
  intro i j h; apply Fin.ext; have hh := congrArg Fin.val h
  simp [coreIndex] at hh; omega

theorem symParam_inj : Function.Injective symParam := by
  intro i j h; exact Fin.ext (congrArg Fin.val h)

theorem base_ne_core (i : Fin 6) (j : Fin 352) : baseIndex i≠coreIndex j := by
  intro h
  have hh := congrArg Fin.val h
  simp [baseIndex,coreIndex] at hh
  omega

theorem sym_ne_base (i : Fin 141) (j : Fin 6) : symParam i≠baseIndex j := by
  intro h
  have hh := congrArg Fin.val h
  simp [symParam,baseIndex] at hh
  omega

theorem sym_ne_core (i : Fin 141) (j : Fin 352) : symParam i≠coreIndex j := by
  intro h
  have hh := congrArg Fin.val h
  simp [symParam,coreIndex] at hh
  omega

theorem base_first (l : Source) (j : Fin 6) :
    first (Sum.inl l : Params) (base j)=if l=baseIndex j then 1 else 0 := by
  simp [base,first,coeff_one,Finsupp.single_eq_zero,coeff_index_single_X]

theorem value_base (l : Fin 6) (p : Poly) :
    first (Sum.inl (baseIndex l) : Params) (value p)=mark (derivative l p) := by
  unfold value evaluation
  rw [first_eval]
  simp only [base_mark,base_first,baseIndex_inj.eq_iff, mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,← denote_derivative,eval_mark]

theorem value_other (l : Source) (hl : ∀ j : Fin 6,l≠baseIndex j) (p : Poly) :
    first (Sum.inl l : Params) (value p)=0 := by
  unfold value evaluation
  rw [first_eval]
  simp [base_first,hl]

theorem fraction_base (l : Fin 6) (n d : Poly) (hd : mark d≠0) :
    first (Sum.inl (baseIndex l) : Params) (fraction n d)=fractionDerivative n d l := by
  rw [first_eq_of_fraction _ _ _ _ (fraction_eq n d hd) (by rwa [value_mark])]
  simp [fractionDerivative,value_base,value_mark]

theorem fraction_other (l : Source) (hl : ∀ j : Fin 6,l≠baseIndex j)
    (n d : Poly) (hd : mark d≠0) :
    first (Sum.inl l : Params) (fraction n d)=0 := by
  rw [first_eq_of_fraction _ _ _ _ (fraction_eq n d hd) (by rwa [value_mark]),
    value_other l hl,value_other l hl]
  simp

theorem core_first (l : Source) (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    first (Sum.inl l : Params) (core q m i)=
      ∑ j : Fin 352,if freeSlot j=(q,m,i) ∧ l=coreIndex j then 1 else 0 := by
  unfold core first
  simp only [map_add,map_sum,coeff_C,Finsupp.single_eq_zero,one_ne_zero,if_false,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : freeSlot j=(q,m,i) <;> simp [h,coeff_index_single_X]

theorem core_base (l : Fin 6) (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    first (Sum.inl (baseIndex l) : Params) (core q m i)=0 := by
  rw [core_first]
  simp [base_ne_core]

theorem core_sym (l : Fin 141) (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    first (Sum.inl (symParam l) : Params) (core q m i)=0 := by
  rw [core_first]
  simp [sym_ne_core]

theorem core_free (l : Fin 352) (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    first (Sum.inl (coreIndex l) : Params) (core q m i)=
      if freeSlot l=(q,m,i) then 1 else 0 := by
  rw [core_first]
  simp only [coreIndex_inj.eq_iff]
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem source_base_jet (l : Fin 6) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inl (baseIndex l) : Params) (source s m i)=lineDerivative l s m i := by
  unfold source lineDerivative
  split
  · rename_i q hq
    unfold mappedCore
    simp only [first,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change first (Sum.inl (baseIndex l) : Params) (v m i k*core q m k)=_
    rw [first_mul,core_base,core_mark,mul_zero,zero_add]
    rw [show first (Sum.inl (baseIndex l) : Params) (v m i k)=embDerivative m i k l
      from fraction_base l _ _ (embDen_mark m)]
  · exact fraction_base l _ _ (outDen_mark m)

theorem source_sym_jet (l : Fin 141) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inl (symParam l) : Params) (source s m i)=0 := by
  unfold source
  split
  · unfold mappedCore
    simp only [first,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    change first (Sum.inl (symParam l) : Params) (v m i k*core _ m k)=0
    rw [first_mul,core_sym,show first (Sum.inl (symParam l) : Params) (v m i k)=0 from
      fraction_other _ (sym_ne_base l) _ _ (embDen_mark m)]
    ring
  · exact fraction_other _ (sym_ne_base l) _ _ (outDen_mark m)

theorem coreAt_iff (s : Fin 48) (q : Fin 16) :
    coreAt s=some q ↔ s=coreLabels q := by decide

theorem source_free_jet (l : Fin 352) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inl (coreIndex l) : Params) (source s m i)=coreDerivative l s m i := by
  have hl : ∀ j : Fin 6,coreIndex l≠baseIndex j := fun j => Ne.symm (base_ne_core j l)
  obtain ⟨q,n,k⟩ := hslot : freeSlot l
  unfold source coreDerivative
  rw [hslot]
  split
  · rename_i q' hq
    have hs := (coreAt_iff s q').mp hq
    unfold mappedCore
    simp only [first,map_sum]
    have ht (j : Fin 8) :
        first (Sum.inl (coreIndex l) : Params) (v m i j*core q' m j)=
        if q'=q ∧ m=n ∧ j=k then vMark m i j else 0 := by
      rw [first_mul,core_free,show first (Sum.inl (coreIndex l) : Params) (v m i j)=0 from
        fraction_other _ hl _ _ (embDen_mark m)]
      simp [hslot,v,vMark,fraction_mark,Prod.mk.injEq,eq_comm,and_assoc]
    simp_rw [ht]
    by_cases h : q'=q ∧ m=n
    · rcases h with ⟨rfl,rfl⟩
      simp [hs]
    · have h' : ¬ (s=coreLabels q ∧ m=n) := by
        simpa [hs,core_injective.eq_iff] using h
      simp [h,h']
  · rename_i hnone
    rw [show first (Sum.inl (coreIndex l) : Params) (o (exteriorAt s) m i)=0 from
      fraction_other _ hl _ _ (outDen_mark m)]
    have hn : s≠coreLabels q := by
      intro h
      have hh := (coreAt_iff s q).mpr h
      rw [hnone] at hh
      contradiction
    simp [hn]

theorem extended_source_jet (l : Source) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inl l : Params) (extended s m i)=first (Sum.inl l : Params) (source s m i) := by
  simp [extended,first,map_sum,coeff_C_mul,coeff_index_single_X]

end Brent.Paper2.Archive.AmbientChart.FormalSource
