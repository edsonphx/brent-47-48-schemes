import Brent.Paper2.Archive.Ambient.IntegerRank

/-! Exact characteristic-zero annihilation of the full source by
the projected normal Jacobian. Sparse arithmetic merely speeds up
the check: the coefficient theorem identifies its result with
ordinary matrix multiplication over Z. -/
namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.SparseRow
open scoped BigOperators

def combine : List (Int × Row) → Row
  | [] => []
  | (a,v)::xs => if a=0 then combine xs else subScaled (-a) (combine xs) v

theorem coefficient_combine (l : List (Int × Row)) (k : Nat) :
    coefficient k (combine l)=(l.map (fun x => x.1*coefficient k x.2)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    by_cases ha : a=0
    · simp [combine,ha,ih]
    · simp only [combine,if_neg ha,coefficient_subScaled,ih,List.map_cons,List.sum_cons]
      ring

def productRow (i : Fin 499) : Row :=
  combine (List.ofFn (fun j : Fin 2304 => (sourceZ i j,normalRow j)))

theorem productRow_entry (i : Fin 499) (k : Fin 4096) :
    coefficient k.val (productRow i)=(sourceZ*normalZ) i k := by
  rw [productRow,coefficient_combine,← List.ofFn_comp',List.sum_ofFn]
  simp only [Function.comp_apply,normal_row_entry,Matrix.mul_apply,normalZ]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_product_rows : ∀ i : Fin 499, productRow i=[] := by decide +kernel

theorem exact_annihilation : sourceZ*normalZ=0 := by
  ext i k
  rw [← productRow_entry,all_product_rows]
  rfl

theorem rational_annihilation : sourceQ*normalQ=0 := by
  rw [← sourceQ_eq,← normalQ_eq,← Matrix.map_mul,exact_annihilation,
    Matrix.map_zero _ (map_zero _)]

/-- Recover the exact modular rank from the same exact integer annihilation
and the two independently checked lower ranks. -/
theorem normal_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun i : Fin 2304 => Brent.SparseRow.decode (K:=ZMod 3)
        (fun k : Fin 4096 => k.val) (normalRow i))))=1805 := by
  let A := sourceZ.map (Int.castRingHom (ZMod 3))
  let B := normalZ.map (Int.castRingHom (ZMod 3))
  have hAB : A*B=0 := by
    have h := congrArg (fun M : Matrix (Fin 499) (Fin 4096) Int =>
      M.map (Int.castRingHom (ZMod 3))) exact_annihilation
    simpa only [A,B,Matrix.map_mul,Matrix.map_zero] using h
  have hA : A.rank=499 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact source_mod3
  have he : (fun i : Fin 2304 => Brent.SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 4096 => k.val) (normalRow i)) = B.row := by
    funext i k
    rw [Brent.SparseRow.decode,normal_row_entry]
    rfl
  have hu := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAB
  rw [hA,Fintype.card_fin] at hu
  have hl := normal_mod3_ge
  rw [he,← Matrix.rank_eq_finrank_span_row] at hl ⊢
  omega

theorem projected_rank : normalQ.rank=1805 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero rational_annihilation
  rw [source_rank,Fintype.card_fin] at h
  have hl := normal_rank_ge
  omega

end Brent.Paper2.Archive.AmbientChart.Differential
