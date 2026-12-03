import Brent.Tensor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# Additive superposition of exact deformations (paper.tex, line 306)

"For two exact deformations of the same base point `P`, the trilinear Brent
expression shows that their additive superposition is exact precisely when
the mixed residual vanishes. With three or more parameters, pairwise checks
suffice if at most two deformations modify each summand."

`solves_add_iff` is the first sentence and `solves_total` the second. The
hypothesis "at most two deformations modify each summand" is stated as:
among any three distinct deformations, one leaves the summand unchanged.
-/
namespace Brent.Paper2.Early.Superposition
open Brent
open scoped BigOperators

variable {R α ι κ : Type*} [CommRing R]

/-- Termwise sum of factor coordinates. -/
def add (d e : Decomposition R α ι) : Decomposition R α ι where
  u s a := d.u s a + e.u s a
  v s a := d.v s a + e.v s a
  w s a := d.w s a + e.w s a

/-- Additive superposition of a finite set of deformations. -/
def total (S : Finset κ) (X : κ → Decomposition R α ι) : Decomposition R α ι where
  u s a := ∑ i ∈ S, (X i).u s a
  v s a := ∑ i ∈ S, (X i).v s a
  w s a := ∑ i ∈ S, (X i).w s a

/-- The deformation `X` does not modify summand `s`. -/
def Vanishes (X : Decomposition R α ι) (s : ι) : Prop :=
  ∀ a, X.u s a = 0 ∧ X.v s a = 0 ∧ X.w s a = 0

/-- Contribution of summand `s` to the mixed residual of `X` and `Y` at `P`. -/
def mixedTerm (P X Y : Decomposition R α ι) (s : ι) (a b c : α × α) : R :=
  (P.u s a + X.u s a + Y.u s a) * (P.v s b + X.v s b + Y.v s b) *
      (P.w s c + X.w s c + Y.w s c)
    - (P.u s a + X.u s a) * (P.v s b + X.v s b) * (P.w s c + X.w s c)
    - (P.u s a + Y.u s a) * (P.v s b + Y.v s b) * (P.w s c + Y.w s c)
    + P.u s a * P.v s b * P.w s c

variable [Fintype ι]

/-- The mixed residual of two deformations. -/
def mixedResidual (P X Y : Decomposition R α ι) (a b c : α × α) : R :=
  ∑ s, mixedTerm P X Y s a b c

theorem mixedResidual_eq (P X Y : Decomposition R α ι) (a b c : α × α) :
    mixedResidual P X Y a b c =
      (add (add P X) Y).entry a b c - (add P X).entry a b c
        - (add P Y).entry a b c + P.entry a b c := by
  unfold mixedResidual Decomposition.entry
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mixedTerm, add]
  ring

/-- Two exact deformations superpose exactly iff their mixed residual vanishes. -/
theorem solves_add_iff [DecidableEq α] {P X Y : Decomposition R α ι}
    (hP : P.Solves) (hX : (add P X).Solves) (hY : (add P Y).Solves) :
    (add (add P X) Y).Solves ↔ ∀ a b c, mixedResidual P X Y a b c = 0 := by
  constructor
  · intro h a b c
    rw [mixedResidual_eq, h a b c, hX a b c, hY a b c, hP a b c]
    ring
  · intro h a b c
    have e := h a b c
    rw [mixedResidual_eq, hX a b c, hY a b c, hP a b c] at e
    linear_combination e

omit [Fintype ι] in
theorem mixedTerm_left_vanish {P X Y : Decomposition R α ι} {s : ι} (h : Vanishes X s)
    (a b c : α × α) : mixedTerm P X Y s a b c = 0 := by
  obtain ⟨h1, -, -⟩ := h a
  obtain ⟨-, h2, -⟩ := h b
  obtain ⟨-, -, h3⟩ := h c
  simp only [mixedTerm, h1, h2, h3]
  ring

omit [Fintype ι] in
theorem mixedTerm_right_vanish {P X Y : Decomposition R α ι} {s : ι} (h : Vanishes Y s)
    (a b c : α × α) : mixedTerm P X Y s a b c = 0 := by
  obtain ⟨h1, -, -⟩ := h a
  obtain ⟨-, h2, -⟩ := h b
  obtain ⟨-, -, h3⟩ := h c
  simp only [mixedTerm, h1, h2, h3]
  ring

omit [Fintype ι] in
theorem total_vanishes {X : κ → Decomposition R α ι} {S : Finset κ} {s : ι}
    (h : ∀ j ∈ S, Vanishes (X j) s) : Vanishes (total S X) s := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · show ∑ j ∈ S, (X j).u s a = 0
    exact Finset.sum_eq_zero fun j hj => (h j hj a).1
  · show ∑ j ∈ S, (X j).v s a = 0
    exact Finset.sum_eq_zero fun j hj => (h j hj a).2.1
  · show ∑ j ∈ S, (X j).w s a = 0
    exact Finset.sum_eq_zero fun j hj => (h j hj a).2.2

omit [Fintype ι] in
/-- Under the two-deformation hypothesis at summand `s`, the mixed term of
an accumulated superposition with a new deformation splits pairwise. -/
theorem mixedTerm_total {P : Decomposition R α ι} {X : κ → Decomposition R α ι}
    {S : Finset κ} {i : κ} (s : ι)
    (hsupp : ∀ j ∈ S, ∀ k ∈ S, j ≠ k →
      Vanishes (X i) s ∨ Vanishes (X j) s ∨ Vanishes (X k) s)
    (a b c : α × α) :
    mixedTerm P (total S X) (X i) s a b c = ∑ j ∈ S, mixedTerm P (X j) (X i) s a b c := by
  classical
  by_cases hXi : Vanishes (X i) s
  · rw [mixedTerm_right_vanish hXi a b c,
      Finset.sum_eq_zero fun j _ => mixedTerm_right_vanish hXi a b c]
  by_cases hex : ∃ j ∈ S, ¬ Vanishes (X j) s
  · obtain ⟨j0, hj0, hn⟩ := hex
    have hzero : ∀ k ∈ S, k ≠ j0 → Vanishes (X k) s := by
      intro k hk hne
      rcases hsupp j0 hj0 k hk (Ne.symm hne) with h | h | h
      · exact absurd h hXi
      · exact absurd h hn
      · exact h
    rw [Finset.sum_eq_single_of_mem j0 hj0
      fun k hk hne => mixedTerm_left_vanish (hzero k hk hne) a b c]
    have hu : ∀ x, (total S X).u s x = (X j0).u s x := fun x => by
      show ∑ k ∈ S, (X k).u s x = _
      exact Finset.sum_eq_single_of_mem j0 hj0 fun k hk hne => (hzero k hk hne x).1
    have hv : ∀ x, (total S X).v s x = (X j0).v s x := fun x => by
      show ∑ k ∈ S, (X k).v s x = _
      exact Finset.sum_eq_single_of_mem j0 hj0 fun k hk hne => (hzero k hk hne x).2.1
    have hw : ∀ x, (total S X).w s x = (X j0).w s x := fun x => by
      show ∑ k ∈ S, (X k).w s x = _
      exact Finset.sum_eq_single_of_mem j0 hj0 fun k hk hne => (hzero k hk hne x).2.2
    simp only [mixedTerm, hu, hv, hw]
  · push_neg at hex
    rw [mixedTerm_left_vanish (total_vanishes hex) a b c,
      Finset.sum_eq_zero fun j hj => mixedTerm_left_vanish (hex j hj) a b c]

/-- Pairwise checks suffice when at most two deformations modify each summand. -/
theorem solves_total [DecidableEq α] [DecidableEq κ] {P : Decomposition R α ι}
    {X : κ → Decomposition R α ι} (S : Finset κ) (hP : P.Solves)
    (hX : ∀ i ∈ S, (add P (X i)).Solves)
    (hXY : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (add (add P (X i)) (X j)).Solves)
    (hsupp : ∀ s, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      Vanishes (X i) s ∨ Vanishes (X j) s ∨ Vanishes (X k) s) :
    (add P (total S X)).Solves := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b c
    rw [← hP a b c]
    unfold Decomposition.entry
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [add, total]
  | insert i S hi ih =>
    have hS : (add P (total S X)).Solves :=
      ih (fun j hj => hX j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk => hXY j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
        (fun s j hj k hk l hl => hsupp s j (Finset.mem_insert_of_mem hj) k
          (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl))
    have hi' : (add P (X i)).Solves := hX i (Finset.mem_insert_self i S)
    have hpair : ∀ j ∈ S, ∀ a b c, mixedResidual P (X j) (X i) a b c = 0 := fun j hj =>
      (solves_add_iff hP (hX j (Finset.mem_insert_of_mem hj)) hi').mp
        (hXY j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i S)
          (by rintro rfl; exact hi hj))
    have hmix : ∀ a b c, mixedResidual P (total S X) (X i) a b c = 0 := by
      intro a b c
      unfold mixedResidual
      rw [Finset.sum_congr rfl fun s _ => mixedTerm_total (P := P) s
        (fun j hj k hk hjk => hsupp s i (Finset.mem_insert_self i S) j
          (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
          (by rintro rfl; exact hi hj) (by rintro rfl; exact hi hk) hjk) a b c,
        Finset.sum_comm]
      exact Finset.sum_eq_zero fun j hj => hpair j hj a b c
    have h3 := (solves_add_iff hP hS hi').mpr hmix
    intro a b c
    rw [← h3 a b c]
    unfold Decomposition.entry
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [add, total, Finset.sum_insert hi]
    ring

end Brent.Paper2.Early.Superposition
