import Brent.Paper2.Archive.AnchorPreservation
import Brent.Paper2.Archive.SeriesCurry
import Brent.Paper2.Archive.Ambient.AmbientFormalQuotient

/-! Universal initial point on the normalized t2=1 slice. The
five base parameters, 352 free core coordinates, and 141 symmetry
coordinates are independent. The fixed anchors are the actual
unit coordinates used by the ambient differential. -/
namespace Brent.Paper2.Archive.SixthLine
open AmbientChart AmbientChart.Differential AmbientChart.FormalSource
open SparseRat TransportCheck
open scoped BigOperators

abbrev Reduced := Fin 498
abbrev K := MvPowerSeries Reduced Rat
abbrev Iterated := PowerSeries K
abbrev Flat := MvPowerSeries (Reduced ⊕ Unit) Rat

def cut : Source := baseIndex 2

def dropIndex (i : Source) : Reduced :=
  Fin.ofNat 498 (if i.val<143 then i.val else i.val-1)

def splitIndex (i : Source) : Reduced ⊕ Unit :=
  if i=cut then Sum.inr () else Sum.inl (dropIndex i)

theorem splitIndex_bijective : Function.Bijective splitIndex := by decide
def indexEquiv : Source ≃ Reduced ⊕ Unit := Equiv.ofBijective splitIndex splitIndex_bijective

theorem cut_value : cut.val=143 := rfl
theorem cut_eq : indexEquiv cut=Sum.inr () := by simp [indexEquiv,splitIndex]
theorem retained_eq (i : Source) (hi : i≠cut) :
    indexEquiv i=Sum.inl (dropIndex i) := by simp [indexEquiv,splitIndex,hi]

theorem sym_retained (i : Fin 141) : symParam i≠cut := sym_ne_base i 2
theorem core_retained (i : Fin 352) : coreIndex i≠cut := Ne.symm (base_ne_core 2 i)
theorem base_retained (i : Fin 6) (h : i≠2) : baseIndex i≠cut :=
  fun hh => h (baseIndex_inj hh)

noncomputable def initialCoordinate (i : Source) : K :=
  if i=cut then 0 else MvPowerSeries.X (dropIndex i)

theorem initialCoordinate_mark (i : Source) :
    MvPowerSeries.constantCoeff (initialCoordinate i)=0 := by
  unfold initialCoordinate
  split_ifs <;> simp

noncomputable def initialBase (i : Fin 6) : K := 1+initialCoordinate (baseIndex i)

theorem initialBase_mark (i : Fin 6) :
    MvPowerSeries.constantCoeff (initialBase i)=1 := by
  simp [initialBase,initialCoordinate_mark]

theorem initialBase_cut : initialBase 2=1 := by
  simp [initialBase,initialCoordinate,cut]

noncomputable def initialCore (q : Fin 16) (m : Fin 3) (i : Fin 8) : K :=
  MvPowerSeries.C (coreMark q m i)+∑ j : Fin 352,
    if freeSlot j=(q,m,i) then initialCoordinate (coreIndex j) else 0

theorem initialCore_mark (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    MvPowerSeries.constantCoeff (initialCore q m i)=coreMark q m i := by
  simp [initialCore,map_sum,initialCoordinate_mark,apply_ite MvPowerSeries.constantCoeff]

theorem free_coverage (q : Fin 16) (m : Fin 3) (i : Fin 8) :
    (∃ j : Fin 352,freeSlot j=(q,m,i)) ↔ m=2 ∨ i≠anchor q m := by decide

theorem initialCore_anchor (q : Fin 16) (m : Fin 3) (hm : m≠2) :
    initialCore q m (anchor q m)=MvPowerSeries.C (coreMark q m (anchor q m)) := by
  have hn (j : Fin 352) : freeSlot j≠(q,m,anchor q m) := by
    intro hj
    have he := (free_coverage q m (anchor q m)).mp ⟨j,hj⟩
    exact he.elim hm (fun h => h rfl)
  simp [initialCore,hn]

theorem initialCore_free (j : Fin 352) :
    initialCore (freeSlot j).1 (freeSlot j).2.1 (freeSlot j).2.2=
      MvPowerSeries.C (coreMark (freeSlot j).1 (freeSlot j).2.1 (freeSlot j).2.2)+
        initialCoordinate (coreIndex j) := by
  unfold initialCore
  congr 1
  simp only [free_injective.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

noncomputable def startEval : P 6 →+* K :=
  MvPolynomial.eval₂Hom (algebraMap Rat K) initialBase

theorem startEval_mark (p : Poly) :
    MvPowerSeries.constantCoeff (startEval (denote p))=mark p := by
  have h : MvPowerSeries.constantCoeff.comp startEval=
      MvPolynomial.eval (fun _ : Fin 6 => (1 : Rat)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [startEval]
    · intro i; simp [startEval,initialBase_mark]
  rw [← RingHom.comp_apply,h,eval_mark]

theorem startEval_unit (p : Poly) (hp : mark p≠0) :
    IsUnit (startEval (denote p)) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [startEval_mark]
  exact isUnit_iff_ne_zero.mpr hp

theorem initialAnchor_unit (q : Fin 16) (m : Fin 3) :
    IsUnit (MvPowerSeries.C (R:=Rat) (σ:=Reduced) (coreMark q m (anchor q m))) :=
  (isUnit_iff_ne_zero.mpr (anchor_units q m)).map MvPowerSeries.C

end Brent.Paper2.Archive.SixthLine
