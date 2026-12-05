import Brent.Paper2.Archive.Ambient.Certificates.Canonical.Core

/-! Support-preserving normalizer and monomial-shift bridges for the original Boolean checker. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates.Canonical
open SparseRat SparsePullback
open scoped AmbientChart

theorem normal_support (p : S) :
    ∀ t ∈ normal p, ∃ u ∈ p, t.1 = u.1 := by
  intro t ht
  obtain ⟨u, hu, he⟩ := collapse_support (sortTerms p) t ht
  have hp : (sortTerms p).Perm p := by
    rw [sortTerms_eq_mergeSort]
    exact List.mergeSort_perm ..
  exact ⟨u, hp.mem_iff.mp hu, he⟩

theorem collisionFree_normal (p : S) (hc : CollisionFree p) : CollisionFree (normal p) :=
  collisionFree_of_support hc (normal_support p)

theorem eqCheck_of_denote_eq (p q : S) (hc : CollisionFree (p ++ neg q))
    (he : denote p = denote q) : eqCheck p q = true := by
  have hn : normal (p ++ neg q) = [] :=
    normal_zero_of_collisionFree _ hc (by simp [he])
  change check (normal (p ++ neg q)) = true
  rw [hn]
  rfl

/-- Normalizing the right side does not require another exhaustive equality
check when both sides' support is known to be collision-free. -/
theorem eqCheck_normal_right (p : S) (hc : CollisionFree p) :
    eqCheck p (normal p) = true := by
  apply eqCheck_of_denote_eq p (normal p) _ (denote_normal p).symm
  apply collisionFree_of_support hc
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact ⟨t, ht, rfl⟩
  · obtain ⟨u, hu, he⟩ := List.mem_map.mp ht
    subst t
    exact normal_support p u hu

theorem key_add (a b : Exponent 6) :
    key (fun i => a i + b i) = key a + key b := by
  unfold key
  rw [List.sum_ofFn, List.sum_ofFn, List.sum_ofFn]
  simp only [Nat.add_mul, Finset.sum_add_distrib]

/-- Multiplication by one monomial translates all packed keys by the same
natural number, preserving collision freedom without exponent bounds. -/
theorem collisionFree_mul_singleton (x : Term 6) (p : S) (hc : CollisionFree p) :
    CollisionFree (mul [x] p) := by
  unfold mul
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  intro a ha b hb he
  obtain ⟨u, hu, hau⟩ := List.mem_map.mp ha
  obtain ⟨v, hv, hbv⟩ := List.mem_map.mp hb
  subst a
  subst b
  change key (fun i => x.1 i + u.1 i) = key (fun i => x.1 i + v.1 i) at he
  rw [key_add, key_add] at he
  have huv := hc u hu v hv (Nat.add_left_cancel he)
  change (fun i => x.1 i + u.1 i) = (fun i => x.1 i + v.1 i)
  rw [huv]

end Brent.Paper2.Archive.AmbientChart.Certificates.Canonical
