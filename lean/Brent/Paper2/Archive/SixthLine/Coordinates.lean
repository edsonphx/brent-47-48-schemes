import Brent.Paper2.Archive.SixthLine.Flow

/-! The universal sixth-line flow gives a coordinate substitution
on all 499 variables. On the initial slice the retained coordinates
are exactly the identity; the omitted base coordinate has time
derivative one. -/
namespace Brent.Paper2.Archive.SixthLine
open AmbientChart AmbientChart.Differential AmbientChart.FormalSource
open QRingTransportFactors
open scoped BigOperators

noncomputable def scalarC (r : Rat) : Iterated :=
  PowerSeries.C (MvPowerSeries.C r)

noncomputable def coordinates (i : Source) : Iterated :=
  if i.val<141 then PowerSeries.C (initialCoordinate i)
  else if i.val<147 then flow.x (Fin.ofNat 6 (i.val-141))-1
  else
    let s := freeSlot (Fin.ofNat 352 (i.val-147))
    flow.z s-scalarC (coreMark s.1 s.2.1 s.2.2)

theorem coordinates_sym (j : Fin 141) :
    coordinates (symParam j)=PowerSeries.C (initialCoordinate (symParam j)) := by
  simp [coordinates,symParam,j.isLt]

theorem coordinates_base (j : Fin 6) :
    coordinates (baseIndex j)=flow.x j-1 := by
  have h : ¬141+j.val<141 := by omega
  have h' : 141+j.val<147 := by omega
  simp [coordinates,baseIndex,h,h',Fin.ofNat,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]

theorem coordinates_core (j : Fin 352) :
    coordinates (coreIndex j)=flow.z (freeSlot j)-
      scalarC (coreMark (freeSlot j).1 (freeSlot j).2.1 (freeSlot j).2.2) := by
  have h : ¬147+j.val<141 := by omega
  have h' : ¬147+j.val<147 := by omega
  simp [coordinates,coreIndex,h,h',Fin.ofNat,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]

theorem coordinates_zero (i : Source) :
    PowerSeries.constantCoeff (coordinates i)=initialCoordinate i := by
  rcases source_cases i with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · simp [coordinates_sym]
  · rw [coordinates_base,map_sub,map_one,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      flow.base0,initialBase]
    ring
  · rw [coordinates_core,map_sub,← PowerSeries.coeff_zero_eq_constantCoeff_apply
        (flow.z (freeSlot j)),flow.factor0,initialTuple,initialCore_free]
    simp [scalarC]
    ring

theorem cut_time_jet : PowerSeries.coeff 1 (coordinates cut)=1 := by
  change PowerSeries.coeff 1 (coordinates (baseIndex 2))=_
  rw [coordinates_base,map_sub,time_derivative]
  simp

noncomputable def flatCoordinates (i : Source) : Flat :=
  SeriesCurry.oneVariable (coordinates i)

theorem flat_mark (i : Source) :
    MvPowerSeries.constantCoeff (flatCoordinates i)=0 := by
  rw [flatCoordinates,SeriesCurry.constant,coordinates_zero,initialCoordinate_mark]

theorem flat_retained_jet (i j : Source) (hj : j≠cut) :
    MvPowerSeries.coeff (Finsupp.single (indexEquiv j) 1) (flatCoordinates i)=
      if i=j then 1 else 0 := by
  rw [retained_eq j hj,flatCoordinates,SeriesCurry.left_jet,coordinates_zero]
  by_cases hi : i=cut
  · subst i
    simp [initialCoordinate,hj,Ne.symm hj]
  · have he : dropIndex j=dropIndex i ↔ i=j := by
      constructor
      · intro h
        apply indexEquiv.injective
        rw [retained_eq i hi,retained_eq j hj,h]
      · rintro rfl; rfl
    simp [initialCoordinate,hi,MvPowerSeries.coeff_index_single_X,he]

theorem flat_cut_jet :
    MvPowerSeries.coeff (Finsupp.single (indexEquiv cut) 1) (flatCoordinates cut)=1 := by
  rw [cut_eq,flatCoordinates,SeriesCurry.right_jet]
  change MvPowerSeries.constantCoeff (PowerSeries.coeff 1 (coordinates cut))=1
  rw [cut_time_jet,map_one]

end Brent.Paper2.Archive.SixthLine
