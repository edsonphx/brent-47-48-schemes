import Brent.Paper2.Early.RationalFamilies.Lwh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Tensor-linear transport of a fixed-support deformation. No invertibility
assumption is used for the tensor identity. Invertibility of the concrete
Laurent maps is a separate geometric obligation. -/
namespace Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
abbrev Terms := Fin 48
abbrev Dec (K : Type*) := Brent.Decomposition K (Fin 4) Terms

section Transport
variable {K : Type*} [CommRing K]

def term (P : Dec K) (s : Terms) (a b c : Entry) : K :=
  P.u s a * P.v s b * P.w s c

def partialTensor (S : Finset Terms) (P : Dec K) (a b c : Entry) : K :=
  ∑ s : Terms, if s ∈ S then term P s a b c else 0

def patch (S : Finset Terms) (P Q : Dec K) : Dec K where
  u s a := if s ∈ S then Q.u s a else P.u s a
  v s a := if s ∈ S then Q.v s a else P.v s a
  w s a := if s ∈ S then Q.w s a else P.w s a

theorem entry_patch (S : Finset Terms) (P Q : Dec K) (a b c : Entry) :
    (patch S P Q).entry a b c =
      P.entry a b c + partialTensor S Q a b c - partialTensor S P a b c := by
  unfold Brent.Decomposition.entry partialTensor
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : s ∈ S <;> simp [patch, term, h] <;> ring

theorem point_eq (P Q : Dec K)
    (hu : ∀ s a, P.u s a = Q.u s a)
    (hv : ∀ s a, P.v s a = Q.v s a)
    (hw : ∀ s a, P.w s a = Q.w s a) : P = Q := by
  cases P with
  | mk pu pv pw =>
    cases Q with
    | mk qu qv qw =>
      have eu : pu = qu := funext (fun s => funext (hu s))
      have ev : pv = qv := funext (fun s => funext (hv s))
      have ew : pw = qw := funext (fun s => funext (hw s))
      cases eu
      cases ev
      cases ew
      rfl

theorem patch_eq (S : Finset Terms) (P Q : Dec K)
    (hu : ∀ s a, s ∉ S → Q.u s a = P.u s a)
    (hv : ∀ s a, s ∉ S → Q.v s a = P.v s a)
    (hw : ∀ s a, s ∉ S → Q.w s a = P.w s a) : patch S P Q = Q := by
  apply point_eq
  · intro s a
    by_cases hs : s ∈ S
    · simp [patch, hs]
    · simp [patch, hs, hu s a hs]
  · intro s a
    by_cases hs : s ∈ S
    · simp [patch, hs]
    · simp [patch, hs, hv s a hs]
  · intro s a
    by_cases hs : s ∈ S
    · simp [patch, hs]
    · simp [patch, hs, hw s a hs]

theorem patch_eq_base (S : Finset Terms) (P Q : Dec K)
    (hu : ∀ s a, s ∈ S → Q.u s a = P.u s a)
    (hv : ∀ s a, s ∈ S → Q.v s a = P.v s a)
    (hw : ∀ s a, s ∈ S → Q.w s a = P.w s a) : patch S P Q = P := by
  apply point_eq
  · intro s a
    by_cases hs : s ∈ S
    · simp [patch, hs, hu s a hs]
    · simp [patch, hs]
  · intro s a
    by_cases hs : s ∈ S
    · simp [patch, hs, hv s a hs]
    · simp [patch, hs]
  · intro s a
    by_cases hs : s ∈ S
    · simp [patch, hs, hw s a hs]
    · simp [patch, hs]

theorem partial_eq_of_exact (S : Finset Terms) (P Q : Dec K)
    (hp : P.Solves) (hq : Q.Solves) (hf : patch S P Q = Q) :
    ∀ a b c, partialTensor S P a b c = partialTensor S Q a b c := by
  intro a b c
  have e := entry_patch S P Q a b c
  rw [hf, hp a b c, hq a b c] at e
  linear_combination e

structure LinearMaps (K : Type*) where
  u : Entry → Entry → K
  v : Entry → Entry → K
  w : Entry → Entry → K

def applyMaps (M : LinearMaps K) (P : Dec K) : Dec K where
  u s a := ∑ i : Entry, M.u a i * P.u s i
  v s a := ∑ i : Entry, M.v a i * P.v s i
  w s a := ∑ i : Entry, M.w a i * P.w s i

theorem partial_applyMaps (S : Finset Terms) (M : LinearMaps K) (P : Dec K)
    (a b c : Entry) :
    partialTensor S (applyMaps M P) a b c =
      ∑ i : Entry, ∑ j : Entry, ∑ k : Entry,
        (M.u a i * M.v b j * M.w c k) * partialTensor S P i j k := by
  classical
  let f := fun s i j k =>
    (M.u a i * M.v b j * M.w c k) * (if s ∈ S then term P s i j k else 0)
  have hs (s : Terms) :
      (if s ∈ S then term (applyMaps M P) s a b c else 0) =
      ∑ i : Entry, ∑ j : Entry, ∑ k : Entry, f s i j k := by
    by_cases h : s ∈ S
    · simp only [h, if_true, term, applyMaps, f]
      let u : Entry → K := fun i => M.u a i * P.u s i
      let v : Entry → K := fun j => M.v b j * P.v s j
      let w : Entry → K := fun k => M.w c k * P.w s k
      change (∑ i : Entry, u i) * (∑ j : Entry, v j) * (∑ k : Entry, w k) = _
      calc
        _ = ∑ i : Entry, u i * (∑ j : Entry, v j) * (∑ k : Entry, w k) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = ∑ i : Entry, ∑ j : Entry, u i * v j * (∑ k : Entry, w k) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = ∑ i : Entry, ∑ j : Entry, ∑ k : Entry, u i * v j * w k := by
          simp only [Finset.mul_sum]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          apply Finset.sum_congr rfl
          intro k hk
          dsimp only [u, v, w]
          ring
    · simp [h, f]
  calc
    _ = ∑ s : Terms, ∑ i : Entry, ∑ j : Entry, ∑ k : Entry, f s i j k := by
      unfold partialTensor
      exact Finset.sum_congr rfl (fun s _ => hs s)
    _ = ∑ i : Entry, ∑ s : Terms, ∑ j : Entry, ∑ k : Entry, f s i j k :=
      Finset.sum_comm
    _ = ∑ i : Entry, ∑ j : Entry, ∑ s : Terms, ∑ k : Entry, f s i j k := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ i : Entry, ∑ j : Entry, ∑ k : Entry, ∑ s : Terms, f s i j k := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = _ := by
      simp only [f, partialTensor, Finset.mul_sum]

/-- The maps preserve equality of partialTensor tensors, not arbitrary Brent tensors. -/
theorem partial_applyMaps_congr (S : Finset Terms) (M : LinearMaps K) (P Q : Dec K)
    (h : ∀ a b c, partialTensor S P a b c = partialTensor S Q a b c) (a b c : Entry) :
    partialTensor S (applyMaps M P) a b c = partialTensor S (applyMaps M Q) a b c := by
  simp only [partial_applyMaps, h]

/-- Apply reciprocal rescalings of layers 1 and 2 (the second and third
Brent factors). This preserves each tensor, even after linear transport. -/
def scalePair (v w : Terms → K) (P : Dec K) : Dec K where
  u := P.u
  v s a := v s * P.v s a
  w s a := w s * P.w s a

theorem partial_scalePair (S : Finset Terms) (v w : Terms → K) (P : Dec K)
    (h : ∀ s, s ∈ S → v s * w s = 1) (a b c : Entry) :
    partialTensor S (scalePair v w P) a b c = partialTensor S P a b c := by
  unfold partialTensor
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hm : s ∈ S
  · simp only [hm, if_true, term, scalePair]
    calc
      _ = (v s * w s) * (P.u s a * P.v s b * P.w s c) := by ring
      _ = _ := by rw [h s hm, one_mul]
  · simp [hm]

/-- Exact gluing: an exact chart and its base agree off the support;
its transported base matches the moving LWH partialTensor tensor. -/
theorem solves_surface (S : Finset Terms) (M : LinearMaps K) (v w : Terms → K)
    (P Q D : Dec K) (hp : P.Solves) (hq : Q.Solves) (hd : D.Solves)
    (hf : patch S P Q = Q)
    (hs : ∀ s, s ∈ S → v s * w s = 1)
    (ha : ∀ a b c, partialTensor S (scalePair v w (applyMaps M P)) a b c =
      partialTensor S D a b c) :
    (patch S D (scalePair v w (applyMaps M Q))).Solves := by
  intro a b c
  rw [entry_patch, hd a b c, partial_scalePair S v w _ hs]
  rw [← partial_applyMaps_congr S M P Q (partial_eq_of_exact S P Q hp hq hf)]
  have hh := ha a b c
  rw [partial_scalePair S v w _ hs] at hh
  rw [hh]
  ring

end Transport
end Brent.Paper2.Early.RationalFamilies
