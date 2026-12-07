import Brent.Paper2.Archive.Ambient.FormalSource

/-! The normal directions are standard coordinate directions, and
all base-dependent coefficients have zero derivative in those directions.
The normal rank witness therefore applies to the actual residual. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open SparseRat TransportCheck Differential MvPowerSeries SeriesJets
open scoped BigOperators

theorem base_normal (l : Normal) (i : Fin 6) :
    first (Sum.inr l : Params) (base i)=0 := by
  simp [first,base,coeff_index_single_X,coeff_one,Finsupp.single_eq_zero]

theorem value_normal (l : Normal) (p : Poly) :
    first (Sum.inr l : Params) (value p)=0 :=
  jet_eval_constant (Sum.inr l) base (base_normal l) (denote p)

theorem fraction_normal (l : Normal) (n d : Poly) (hd : mark d≠0) :
    first (Sum.inr l : Params) (fraction n d)=0 := by
  rw [first_eq_of_fraction _ _ _ _ (fraction_eq n d hd)
    (by rwa [value_mark]),value_normal,value_normal]
  simp

theorem core_normal (l : Normal) (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    first (Sum.inr l : Params) (core q m i)=0 := by
  simp [core,first,coeff_C,coeff_index_single_X,map_sum,apply_ite (coeff _),
    Finsupp.single_eq_zero]

theorem source_normal (l : Normal) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inr l : Params) (source s m i)=0 := by
  unfold source
  split
  · simp only [mappedCore,first,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    change first (Sum.inr l : Params) (v m i j*core _ m j)=0
    rw [first_mul,core_normal,show first (Sum.inr l : Params) (v m i j)=0 from
      fraction_normal l _ _ (embDen_mark m)]
    ring
  · exact fraction_normal l _ _ (outDen_mark m)

def slot (s : Fin 48) (m : Fin 3) (i : Fin 16) : Fin 2304 :=
  ⟨48*s.val+16*m.val+i.val,by
    have hs := s.isLt; have hm := m.isLt; have hi := i.isLt
    omega⟩

theorem slot_roundtrip : ∀ j : Fin 2304,
    slot (slotTerm j) (slotMode j) (slotEntry j)=j := by decide
theorem slot_term : ∀ s m i, slotTerm (slot s m i)=s := by decide
theorem slot_mode : ∀ s m i, slotMode (slot s m i)=m := by decide
theorem slot_entry : ∀ s m i, slotEntry (slot s m i)=i := by decide

noncomputable def extended (s : Fin 48) (m : Fin 3) (i : Fin 16) : S :=
  source s m i + ∑ l : Normal,
    C (complement l (slot s m i))*X (Sum.inr l)

theorem extended_mark (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    constantCoeff (extended s m i)=sparseMark s m i := by
  simp [extended,source_mark,map_sum]

theorem extended_normal (l : Normal) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inr l : Params) (extended s m i)=complement l (slot s m i) := by
  simp only [extended,first,map_add,map_sum]
  change first (Sum.inr l : Params) (source s m i)+
    (∑ j : Normal, first (Sum.inr l : Params)
      (C (complement j (slot s m i))*X (Sum.inr j)))=_
  rw [source_normal,zero_add]
  simp [first,coeff_C_mul,coeff_index_single_X,Finset.sum_ite_eq]

end Brent.Paper2.Archive.AmbientChart.FormalSource
