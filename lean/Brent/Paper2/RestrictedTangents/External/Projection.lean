import Brent.Paper2.RestrictedTangents.External.QuartetCoverData
import Brent.Paper2.Rank.CheckBlocks
import Brent.Census.Minors

/-! Rank certificates for the restrictions of the 55 packed gauge-fixed
kernel candidates. Each certificate uses only 51 selected coordinate rows
and 55 coefficient columns. All source rows are read directly from the
same 55 archived vectors. A separate kernel-basis theorem binds those
vectors to the original Brent differential. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.PackedRank

abbrev Basis55 := Fin 55 → Row

def coordinateTerm (x : Fin 2304) : Fin 48 :=
  ⟨x.val / 48, by have h := x.isLt; omega⟩

def projection (B : Basis55) (F : Finset (Fin 48)) :
    Matrix (Fin 2304) (Fin 55) (ZMod 3) :=
  fun x i => if coordinateTerm x ∈ F then value 3 (B i) x.val else 0

theorem valueNat_cast (v : Row) (k : Nat) :
    (valueNat v k : ZMod 3) = value 3 v k := by
  simp [valueNat,value]

structure ProjectionWitness where
  coordinates : Array (Fin 2304)
  rows : Array Row
  ops : Array (Nat × Nat)
  selected : Array (Fin 51)
  pivots : Array (Fin 55)
  coverage : Array (Fin 51)

def ProjectionWitness.coord (w : ProjectionWitness) (i : Fin 51) : Fin 2304 :=
  w.coordinates.getD i.val 0

def ProjectionWitness.trace (w : ProjectionWitness) : Trace 51 55 51 where
  reduced i := w.rows.getD i.val zero
  operations i :=
    let a := w.ops.getD i.val (0,0)
    RankWitness.decodeOps a.1 a.2
  select i := w.selected.getD i.val 0
  pivot i := w.pivots.getD i.val 0
  cover i := some (w.coverage.getD i.val 0)

def ProjectionWitness.original (w : ProjectionWitness) (B : Basis55)
    (i : Fin 51) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 55 =>
    (j.val, (valueNat (B j) (w.coord i).val : Int))

theorem ProjectionWitness.original_correct (w : ProjectionWitness) (B : Basis55)
    (F : Finset (Fin 48)) (hF : ∀ i, coordinateTerm (w.coord i) ∈ F)
    (i : Fin 51) (j : Fin 55) :
    SparseRow.decode (K:=ZMod 3) Fin.val (w.original B i) j =
      projection B F (w.coord i) j := by
  rw [SparseRow.decode,ProjectionWitness.original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp [projection,hF,valueNat_cast]

theorem ProjectionWitness.rank_ge (w : ProjectionWitness) (B : Basis55)
    (F : Finset (Fin 48))
    (hF : ∀ i, coordinateTerm (w.coord i) ∈ F)
    (hs : ∀ i, checkStep 3 (w.original B) w.trace i = true)
    (hp : ∀ i, checkPivot 3 w.trace i = true)
    (hc : ∀ i, checkCover w.trace i = true)
    (ho : ∀ i, checkOrder w.trace i = true) :
    51 ≤ (projection B F).rank := by
  let M := (projection B F).submatrix w.coord (Equiv.refl (Fin 55))
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 55))
    (w.original B) w.trace hs hp hc (order_of_checks _ ho)
  have he : (fun i : Fin 51 => SparseRow.decode (K:=ZMod 3)
      (fun j : Fin 55 => ((Equiv.refl (Fin 55)) j).val) (w.original B i)) = M.row := by
    funext i j
    exact w.original_correct B F hF i j
  rw [he] at h
  have hr : M.rank = 51 := by rw [Matrix.rank_eq_finrank_span_row]; exact h
  exact hr.ge.trans (Matrix.rank_submatrix_le w.coord (Equiv.refl (Fin 55)) _)

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.ProjectionWitness.rank_ge
