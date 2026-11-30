import Brent.Paper2.Archive.Ambient.SymmetrySourceJet
import Brent.Formal.FormalInverse

/-! Formal inverse for the actual source-plus-normal coordinates.
The linear matrix is identified entrywise with the 499+1805
differential, not assumed to have full rank. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential SeriesJets Brent.Formal
open scoped BigOperators

noncomputable def coordinates (k : Fin 2304) : S :=
  factor acted (slotTerm k) (slotMode k) (slotEntry k)-
    C (sparseMark (slotTerm k) (slotMode k) (slotEntry k))

theorem coordinates_mark (k : Fin 2304) : constantCoeff (coordinates k)=0 := by
  have h := congrArg (fun d => factor d (slotTerm k) (slotMode k) (slotEntry k)) acted_mark
  rw [map_factor,factor_marked] at h
  simp [coordinates,h]

theorem source_entry_sym (j : Fin 141) (k : Fin 2304) :
    sourceQ (symParam j) k=symDerivative j (slotTerm k) (slotMode k) (slotEntry k) := by
  simp [sourceQ,sourceEntry,symParam,slotTerm,slotMode,slotEntry,j.isLt]

theorem source_entry_base (j : Fin 6) (k : Fin 2304) :
    sourceQ (baseIndex j) k=lineDerivative j (slotTerm k) (slotMode k) (slotEntry k) := by
  have h : ¬141+j.val<141 := by omega
  have h' : 141+j.val<147 := by omega
  simp [sourceQ,sourceEntry,baseIndex,slotTerm,slotMode,slotEntry,h,h',Fin.ofNat,
    Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]

theorem source_entry_core (j : Fin 352) (k : Fin 2304) :
    sourceQ (coreIndex j) k=coreDerivative j (slotTerm k) (slotMode k) (slotEntry k) := by
  have h : ¬147+j.val<141 := by omega
  have h' : ¬147+j.val<147 := by omega
  simp [sourceQ,sourceEntry,coreIndex,slotTerm,slotMode,slotEntry,h,h',Fin.ofNat,
    Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]

theorem source_cases (l : Source) :
    (∃ j : Fin 141,l=symParam j) ∨
    (∃ j : Fin 6,l=baseIndex j) ∨
    (∃ j : Fin 352,l=coreIndex j) := by
  by_cases h : l.val<141
  · left; exact ⟨⟨l.val,h⟩,Fin.ext rfl⟩
  · by_cases h' : l.val<147
    · right; left
      exact ⟨⟨l.val-141,by omega⟩,Fin.ext (by simp [baseIndex]; omega)⟩
    · right; right
      exact ⟨⟨l.val-147,by have := l.isLt; omega⟩,Fin.ext (by simp [coreIndex]; omega)⟩

theorem coordinate_first (l : Params) (k : Fin 2304) :
    first l (coordinates k)=fullDifferential l k := by
  have hc : first l (coordinates k)=
      first l (factor acted (slotTerm k) (slotMode k) (slotEntry k)) := by
    simp [coordinates,first,coeff_C,Finsupp.single_eq_zero]
  rw [hc]
  cases l with
  | inl l =>
    change _=sourceQ l k
    rcases source_cases l with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    · rw [first_symmetry,source_entry_sym]
    · rw [acted_first_other _ (by
          intro i h
          exact sym_ne_base i j (Sum.inl.inj h).symm),
        extended_source_jet,source_base_jet,source_entry_base]
    · rw [acted_first_other _ (by
          intro i h
          exact sym_ne_core i j (Sum.inl.inj h).symm),
        extended_source_jet,source_free_jet,source_entry_core]
  | inr l =>
    change _=complement l k
    rw [acted_first_other _ (by intro j h; cases h),extended_normal,slot_roundtrip]

noncomputable def paramEquiv : Params ≃ Fin 2304 :=
  Fintype.equivOfCardEq (by simp)

noncomputable def linearMatrix : Matrix (Fin 2304) (Fin 2304) Rat :=
  fun k l => fullDifferential (paramEquiv.symm l) k

theorem linearMatrix_kernel (x : Fin 2304 → Rat) (hx : linearMatrix.mulVec x=0) : x=0 := by
  let a : Fin 499 → Rat := fun i => x (paramEquiv (Sum.inl i))
  let b : Fin 1805 → Rat := fun i => x (paramEquiv (Sum.inr i))
  have hs : sourceQ.vecMul a+complement.vecMul b=0 := by
    funext k
    have hk := congrFun hx k
    change (∑ l : Fin 2304,linearMatrix k l*x l)=0 at hk
    have he :
        (∑ l : Params,fullDifferential l k*x (paramEquiv l))=
          ∑ l : Fin 2304,linearMatrix k l*x l := by
      apply Fintype.sum_equiv paramEquiv
      intro l
      simp [linearMatrix]
    rw [← he,Fintype.sum_sum_type] at hk
    simpa [Matrix.vecMul,dotProduct,fullDifferential,a,b,mul_comm] using hk
  obtain ⟨ha,hb⟩ := full_left_kernel a b hs
  funext k
  obtain ⟨l,rfl⟩ := paramEquiv.surjective k
  cases l with
  | inl i => exact congrFun ha i
  | inr i => exact congrFun hb i

theorem linearMatrix_unit : IsUnit linearMatrix := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  apply sub_eq_zero.mp
  apply linearMatrix_kernel
  rw [Matrix.mulVec_sub,h,sub_self]

theorem linear_part :
    (Matrix.of fun k l => coeff (Finsupp.single (paramEquiv.symm l) 1) (coordinates k))=
      linearMatrix := by
  ext k l
  exact coordinate_first (paramEquiv.symm l) k

abbrev AmbientSeries := MvPowerSeries (Fin 2304) Rat

noncomputable def substitution : AmbientSeries →+* S :=
  (substAlgHom (hasSubst_of_constantCoeff_zero coordinates_mark)).toRingHom

theorem substitution_bijective : Function.Bijective substitution := by
  have h := subst_bijective_equiv paramEquiv coordinates_mark
    (by rw [linear_part]; exact linearMatrix_unit)
  exact h

noncomputable def coordinateEquiv : AmbientSeries ≃+* S :=
  RingEquiv.ofBijective substitution substitution_bijective

theorem substitution_X (k : Fin 2304) : substitution (X k)=coordinates k := by
  exact substAlgHom_X _ k

theorem substitution_C (r : Rat) : substitution (C r)=C r := by
  simp [substitution]

end Brent.Paper2.Archive.AmbientChart.FormalSource
