import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! A linear gap-expansion checker for the original sparse archive.
The legacy mathematical definition of dense is unchanged. A generic proof
relates the old array-update fold to the gap expansion for every increasing,
in-bounds row, so neither implementation nor cached data is trusted. -/
namespace Brent.Paper2.ActualJacobianKernel

def orderedWithin (width cursor : Nat) : SparseRow.Row → Bool
  | [] => true
  | (j,_) :: xs =>
    decide (cursor ≤ j ∧ j < width) && orderedWithin width (j+1) xs

def expandGaps (width cursor : Nat) : SparseRow.Row → List Int
  | [] => List.replicate (width-cursor) 0
  | (j,v) :: xs =>
    List.replicate (j-cursor) 0 ++ v :: expandGaps width (j+1) xs

private theorem set_zeros (a b : Nat) (v : Int) :
    (List.replicate (a+1+b) (0 : Int)).set a v =
      List.replicate a 0 ++ v :: List.replicate b 0 := by
  induction a with
  | zero =>
    simp [Nat.add_comm 1 b, List.replicate_succ]
  | succ a ih =>
    rw [show a.succ+1+b = (a+1+b)+1 by omega]
    simp only [List.replicate_succ, List.set_cons_succ, List.cons_append, ih]

private theorem foldList_eq_expand (w : Nat) (xs : SparseRow.Row)
    (cursor : Nat) (pre : List Int) (hp : pre.length = cursor)
    (h : orderedWithin w cursor xs = true) :
    xs.foldl (fun a p => a.set p.1 p.2)
      (pre ++ List.replicate (w-cursor) 0) =
      pre ++ expandGaps w cursor xs := by
  induction xs generalizing cursor pre with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨j,v⟩
    have hh : (decide (cursor ≤ j ∧ j < w) &&
        orderedWithin w (j+1) xs) = true := h
    obtain ⟨hj,ht⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hcur,hwidth⟩ := of_decide_eq_true hj
    have hpre : pre.length ≤ j := by omega
    have hset : (pre ++ List.replicate (w-cursor) (0 : Int)).set j v =
        (pre ++ List.replicate (j-cursor) 0 ++ [v]) ++
          List.replicate (w-(j+1)) 0 := by
      rw [List.set_append_right j v hpre, hp]
      rw [show w-cursor = (j-cursor)+1+(w-(j+1)) by omega, set_zeros]
      simp [List.append_assoc]
    have hp' : (pre ++ List.replicate (j-cursor) (0 : Int) ++ [v]).length = j+1 := by
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, hp]
      omega
    simp only [List.foldl_cons, hset]
    rw [ih (j+1) (pre ++ List.replicate (j-cursor) 0 ++ [v]) hp' ht] <;>
      simp [expandGaps, List.append_assoc]

private theorem toList_foldSet (xs : SparseRow.Row) (a : Array Int) :
    (xs.foldl (fun a p => a.set! p.1 p.2) a).toList =
      xs.foldl (fun a p => a.set p.1 p.2) a.toList := by
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons]
    calc
      _ = xs.foldl (fun a q => a.set q.1 q.2) (a.set! p.1 p.2).toList :=
        ih (a.set! p.1 p.2)
      _ = _ := by
        simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

/-- Prove equality to the original array-update semantics without replaying
any of its array writes in the kernel. -/
theorem fold_eq_expand (w : Nat) (xs : SparseRow.Row)
    (h : orderedWithin w 0 xs = true) :
    xs.foldl (fun a p => a.set! p.1 p.2) (Array.replicate w (0 : Int)) =
      (expandGaps w 0 xs).toArray := by
  apply Array.toList_inj.mp
  rw [toList_foldSet, Array.toList_replicate, List.toList_toArray]
  simpa using foldList_eq_expand w xs 0 [] rfl h

end Brent.Paper2.ActualJacobianKernel
