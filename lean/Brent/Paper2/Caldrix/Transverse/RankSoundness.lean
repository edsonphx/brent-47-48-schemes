import Brent.Paper2.Caldrix.Transverse.Rows
import Brent.Paper2.Rank.CheckBlocks
import Brent.Paper2.Residual.RationalReduction
import Brent.Paper2.Vectrix.ScalarKernel

/-! Verify the actual 147-coordinate rational minor, then transfer its
rank to the original ambient directions. All denominator reductions
and packed elimination steps are checked inside Lean. -/
namespace Brent.Paper2.Caldrix.Transverse
open Brent Brent.Paper2.Early.Helios Brent.PackedRank
open Brent.Paper2.Residual.RationalReduction

abbrev Minor := Matrix (Fin 147) (Fin 147) Rat

def residueInt (z : ZMod 3) : Int :=
  if z = 0 then 0 else if z = 1 then 1 else 2

theorem residueInt_cast : ∀ z : ZMod 3, (residueInt z : ZMod 3) = z := by
  decide +kernel

def original (M : Minor) (i : Fin 147) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 147 =>
    (j.val,residueInt (red (p:=3) (M i j)))

theorem original_correct (M : Minor) (i j : Fin 147) :
    SparseRow.decode (K:=ZMod 3) (fun k : Fin 147 => k.val) (original M i) j =
      red (p:=3) (M i j) := by
  rw [SparseRow.decode,original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp [residueInt_cast]

def goodRow (M : Minor) (i : Fin 147) : Bool :=
  decide (∀ j : Fin 147, ((M i j).den : ZMod 3) ≠ 0)

def rowCheck (M : Minor) (t : Trace 147 147 147) (i : Fin 147) : Bool :=
  checkStep 3 (original M) t i && goodRow M i

theorem modular_rank (M : Minor) (t : Trace 147 147 147)
    (hs : ∀ i, rowCheck M t i = true)
    (hp : ∀ i, checkPivot 3 t i = true)
    (hc : ∀ i, checkCover t i = true)
    (ho : ∀ i, checkOrder t i = true) :
    (M.map (red (p:=3))).rank = 147 := by
  have hstep : ∀ i, checkStep 3 (original M) t i = true :=
    fun i => (Bool.and_eq_true.mp (hs i)).1
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 147))
    (original M) t hstep hp hc (order_of_checks t ho)
  have he : (fun i : Fin 147 =>
      SparseRow.decode (K:=ZMod 3) (fun j : Fin 147 => ((Equiv.refl (Fin 147)) j).val)
        (original M i)) = (M.map (red (p:=3))).row := by
    funext i j
    exact original_correct M i j
  rw [he] at h
  rw [Matrix.rank_eq_finrank_span_row]
  exact h

theorem rational_det (M : Minor) (t : Trace 147 147 147)
    (hs : ∀ i, rowCheck M t i = true)
    (hp : ∀ i, checkPivot 3 t i = true)
    (hc : ∀ i, checkCover t i = true)
    (ho : ∀ i, checkOrder t i = true) : M.det ≠ 0 := by
  have hg : ∀ i j, good (p:=3) (M i j) := by
    intro i j
    have h : goodRow M i = true := (Bool.and_eq_true.mp (hs i)).2
    change decide (∀ j : Fin 147, ((M i j).den : ZMod 3) ≠ 0) = true at h
    exact (of_decide_eq_true h) j
  let N := M.map (red (p:=3))
  have hr : N.rank = 147 := modular_rank M t hs hp hc ho
  have hli : LinearIndependent (ZMod 3) N.row := by
    apply linearIndependent_of_finrank_span_eq_card
    rw [← Matrix.rank_eq_finrank_span_row]
    simpa using hr
  have hd : N.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hli)).ne_zero
  exact Brent.Paper2.Residual.RationalReduction.det_nonzero M hg hd

theorem source_independent (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (cols : Fin 147 → Fin 2304)
    (h : (projected t dir cols).det ≠ 0) :
    LinearIndependent Rat (rows t dir) := by
  let restrict : (V → Rat) →ₗ[Rat] (Fin 147 → Rat) :=
    { toFun := fun f j => f ((variableNumber 48).symm (cols j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp restrict
    (Matrix.linearIndependent_rows_of_det_ne_zero h)

def first146 (t : Rat) (dir : Fin 141 → Orbit.Generator 48) :
    Fin 146 → V → Rat := fun i => rows t dir i.castSucc

theorem first146_independent (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (h : LinearIndependent Rat (rows t dir)) :
    LinearIndependent Rat (first146 t dir) :=
  h.comp Fin.castSucc (fun i j hij => Fin.ext (congrArg Fin.val hij))

theorem rank146 (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (h : LinearIndependent Rat (rows t dir)) :
    Module.finrank Rat (Submodule.span Rat (Set.range (first146 t dir))) = 146 :=
  (finrank_span_eq_card (first146_independent t dir h)).trans (Fintype.card_fin 146)

theorem rank147 (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (h : LinearIndependent Rat (rows t dir)) :
    Module.finrank Rat (Submodule.span Rat (Set.range (rows t dir))) = 147 :=
  (finrank_span_eq_card h).trans (Fintype.card_fin 147)

theorem witness_row (t : Rat) (dir : Fin 141 → Orbit.Generator 48) :
    rows t dir 146 = (External.variation t).coordinates := by
  funext x
  simp [rows]

theorem outside_first146 (t : Rat) (dir : Fin 141 → Orbit.Generator 48)
    (h : LinearIndependent Rat (rows t dir)) :
    (External.variation t).coordinates ∉
      Submodule.span Rat (Set.range (first146 t dir)) := by
  intro hw
  have hsub : Submodule.span Rat (Set.range (rows t dir)) ≤
      Submodule.span Rat (Set.range (first146 t dir)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val < 146
    · apply Submodule.subset_span
      refine ⟨⟨i.val,hi⟩,?_⟩
      unfold first146
      congr 1
      exact Fin.ext rfl
    · have he : i = 146 := Fin.ext (by omega)
      rw [he,witness_row]
      exact hw
  have hle := Submodule.finrank_mono hsub
  rw [rank147 t dir h,rank146 t dir h] at hle
  omega

end Brent.Paper2.Caldrix.Transverse
