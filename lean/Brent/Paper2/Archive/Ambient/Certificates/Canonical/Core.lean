import Brent.Paper2.Archive.Ambient.Polynomial
import Mathlib.Data.List.Chain

/-! A sufficient, explicit completeness condition for the existing checker.
Packed-key equality is used only under `CollisionFree`. No claim is made
that the base-64 key is injective on arbitrary exponent vectors. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates.Canonical
open SparseRat SparsePullback
open scoped AmbientChart

def CollisionFree (p : S) : Prop :=
  ∀ x ∈ p, ∀ y ∈ p, key x.1 = key y.1 → x.1 = y.1

private theorem combineHead_support (x : Term 6) (p : S) :
    ∀ t ∈ combineHead x p, t.1 = x.1 ∨ ∃ u ∈ p, t.1 = u.1 := by
  by_cases hx : x.2 = 0
  · intro t ht
    exact Or.inr ⟨t, by simpa [combineHead, hx] using ht, rfl⟩
  · cases p with
    | nil => simp [combineHead, hx]
    | cons y ys =>
      by_cases he : x.1 = y.1
      · by_cases hc : x.2 + y.2 = 0
        · intro t ht
          simp only [combineHead, if_neg hx, if_pos he, if_pos hc] at ht
          exact Or.inr ⟨t, List.mem_cons_of_mem y ht, rfl⟩
        · intro t ht
          simp only [combineHead, if_neg hx, if_pos he, if_neg hc] at ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact Or.inl rfl
          · exact Or.inr ⟨t, List.mem_cons_of_mem y ht, rfl⟩
      · intro t ht
        simp only [combineHead, if_neg hx, if_neg he] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr ⟨t, ht, rfl⟩

theorem collapse_support (p : S) :
    ∀ t ∈ collapse p, ∃ u ∈ p, t.1 = u.1 := by
  induction p with
  | nil => simp [collapse]
  | cons x p ih =>
    intro t ht
    change t ∈ combineHead x (collapse p) at ht
    rcases combineHead_support x (collapse p) t ht with he | ⟨u, hu, he⟩
    · exact ⟨x, List.mem_cons_self .., he⟩
    · obtain ⟨v, hv, hev⟩ := ih u hu
      exact ⟨v, List.mem_cons_of_mem x hv, he.trans hev⟩

private theorem combineHead_nonzero (x : Term 6) (p : S)
    (hp : ∀ t ∈ p, t.2 ≠ 0) : ∀ t ∈ combineHead x p, t.2 ≠ 0 := by
  by_cases hx : x.2 = 0
  · simpa [combineHead, hx] using hp
  · cases p with
    | nil => simp [combineHead, hx]
    | cons y ys =>
      by_cases he : x.1 = y.1
      · by_cases hc : x.2 + y.2 = 0
        · intro t ht
          simp only [combineHead, if_neg hx, if_pos he, if_pos hc] at ht
          exact hp t (List.mem_cons_of_mem y ht)
        · intro t ht
          simp only [combineHead, if_neg hx, if_pos he, if_neg hc] at ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hc
          · exact hp t (List.mem_cons_of_mem y ht)
      · intro t ht
        simp only [combineHead, if_neg hx, if_neg he] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hx
        · exact hp t ht

theorem collapse_nonzero (p : S) : ∀ t ∈ collapse p, t.2 ≠ 0 := by
  induction p with
  | nil => simp [collapse]
  | cons x p ih => exact combineHead_nonzero x (collapse p) ih

theorem collisionFree_of_support {p q : S} (hp : CollisionFree p)
    (hs : ∀ t ∈ q, ∃ u ∈ p, t.1 = u.1) : CollisionFree q := by
  intro x hx y hy he
  obtain ⟨a, ha, hxa⟩ := hs x hx
  obtain ⟨b, hb, hyb⟩ := hs y hy
  rw [hxa, hyb] at he ⊢
  exact hp a ha b hb he

theorem collapse_strict (p : S)
    (hs : p.Pairwise (fun x y => key x.1 ≤ key y.1))
    (hc : CollisionFree p) :
    (collapse p).Pairwise (fun x y => key x.1 < key y.1) := by
  induction p with
  | nil => simp [collapse]
  | cons x p ih =>
    obtain ⟨hxp, hp⟩ := List.pairwise_cons.mp hs
    have hcp : CollisionFree p := by
      intro a ha b hb he
      exact hc a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) he
    have ht := ih hp hcp
    have hle : ∀ y ∈ collapse p, key x.1 ≤ key y.1 := by
      intro y hy
      obtain ⟨z, hz, he⟩ := collapse_support p y hy
      rw [he]
      exact hxp z hz
    have heq : ∀ y ∈ collapse p, key x.1 = key y.1 → x.1 = y.1 := by
      intro y hy hk
      obtain ⟨z, hz, he⟩ := collapse_support p y hy
      rw [he] at hk ⊢
      exact hc x (List.mem_cons_self ..) z (List.mem_cons_of_mem x hz) hk
    change (combineHead x (collapse p)).Pairwise _
    by_cases hx : x.2 = 0
    · simpa [combineHead, hx] using ht
    · cases hh : collapse p with
      | nil => simp [combineHead, hx]
      | cons y ys =>
        rw [hh] at ht hle heq
        obtain ⟨hys, htail⟩ := List.pairwise_cons.mp ht
        by_cases hxy : x.1 = y.1
        · by_cases hsum : x.2 + y.2 = 0
          · simpa [combineHead, hx, hh, hxy, hsum] using htail
          · simp only [combineHead, if_neg hx, if_pos hxy, if_neg hsum]
            apply List.pairwise_cons.mpr
            exact ⟨by simpa only [hxy] using hys, htail⟩
        · have hlt : key x.1 < key y.1 := by
            have h := hle y (List.mem_cons_self ..)
            have hn : key x.1 ≠ key y.1 := by
              intro he
              exact hxy (heq y (List.mem_cons_self ..) he)
            omega
          simp only [combineHead, if_neg hx, if_neg hxy]
          apply List.pairwise_cons.mpr
          refine ⟨?_, List.pairwise_cons.mpr ⟨hys, htail⟩⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hlt
          · exact lt_trans hlt (hys z hz)

private theorem ex_injective : Function.Injective (@ex 6) := by
  intro a b h
  exact Finsupp.equivFunOnFinite.symm.injective h

private theorem coeff_zero_of_absent (e : Exponent 6) (p : S)
    (hp : ∀ t ∈ p, t.1 ≠ e) : MvPolynomial.coeff (ex e) (denote p) = 0 := by
  induction p with
  | nil => simp
  | cons x p ih =>
    have hx : ex x.1 ≠ ex e := fun he => hp x (List.mem_cons_self ..) (ex_injective he)
    have ht : ∀ t ∈ p, t.1 ≠ e := fun t ht => hp t (List.mem_cons_of_mem x ht)
    simp only [denote_cons, MvPolynomial.coeff_add, mono, MvPolynomial.coeff_monomial,
      if_neg hx, ih ht, zero_add]

theorem eq_nil_of_strict_zero (p : S)
    (hs : p.Pairwise (fun x y => key x.1 < key y.1))
    (hn : ∀ t ∈ p, t.2 ≠ 0) (hz : denote p = 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons x p =>
    have hp : ∀ t ∈ p, t.1 ≠ x.1 := by
      intro t ht he
      have hlt := (List.pairwise_cons.mp hs).1 t ht
      rw [he] at hlt
      exact Nat.lt_irrefl _ hlt
    have hcoeff := congrArg (MvPolynomial.coeff (ex x.1)) hz
    simp only [denote_cons, MvPolynomial.coeff_add, mono, MvPolynomial.coeff_monomial,
      coeff_zero_of_absent x.1 p hp, add_zero,
      MvPolynomial.coeff_zero] at hcoeff
    exact False.elim (hn x (List.mem_cons_self ..) hcoeff)

private theorem sortTerms_sorted (p : S) :
    (sortTerms p).Pairwise (fun x y => key x.1 ≤ key y.1) := by
  rw [sortTerms_eq_mergeSort]
  have ht (a b c : Term 6) :
      decide (key a.1 ≤ key b.1) = true → decide (key b.1 ≤ key c.1) = true →
        decide (key a.1 ≤ key c.1) = true := by
    simp only [decide_eq_true_eq]
    exact le_trans
  have htotal (a b : Term 6) :
      (decide (key a.1 ≤ key b.1) || decide (key b.1 ≤ key a.1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort ht htotal p

theorem normal_zero_of_collisionFree (p : S) (hc : CollisionFree p)
    (hz : denote p = 0) : normal p = [] := by
  have hp : (sortTerms p).Perm p := by
    rw [sortTerms_eq_mergeSort]
    exact List.mergeSort_perm ..
  have hs : CollisionFree (sortTerms p) := by
    intro x hx y hy he
    exact hc x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy) he
  apply eq_nil_of_strict_zero
  · exact collapse_strict (sortTerms p) (sortTerms_sorted p) hs
  · exact collapse_nonzero (sortTerms p)
  · simpa only [denote_normal] using hz

theorem collisionFree_append_neg (p : S) (hc : CollisionFree p) :
    CollisionFree (p ++ neg p) := by
  apply collisionFree_of_support hc
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact ⟨t, ht, rfl⟩
  · obtain ⟨u, hu, he⟩ := List.mem_map.mp ht
    subst t
    exact ⟨u, hu, rfl⟩

/-- A conditional reflexivity theorem for the original Boolean checker.
The premise excludes precisely the packed-key collision obstruction. -/
theorem eqCheck_self (p : S) (hc : CollisionFree p) : eqCheck p p = true := by
  have hn : normal (p ++ neg p) = [] :=
    normal_zero_of_collisionFree _ (collisionFree_append_neg p hc) (by simp)
  change check (normal (p ++ neg p)) = true
  rw [hn]
  rfl

theorem collisionFree_of_strict (p : S)
    (hs : p.Pairwise (fun x y => key x.1 < key y.1)) : CollisionFree p := by
  induction p with
  | nil => simp [CollisionFree]
  | cons x p ih =>
    obtain ⟨hx, hp⟩ := List.pairwise_cons.mp hs
    intro a ha b hb he
    rcases List.mem_cons.mp ha with hax | hat
    · subst a
      rcases List.mem_cons.mp hb with hbx | hbt
      · subst b
        rfl
      · have h := hx b hbt
        omega
    · rcases List.mem_cons.mp hb with hbx | hbt
      · subst b
        have h := hx a hat
        omega
      · exact ih hp a hat b hbt he

/-- The collision condition can be certified with a linear adjacent-key
check on a literal witness, rather than all pairs of monomials. -/
theorem collisionFree_of_keyChain (p : S)
    (hs : (p.map (fun t => key t.1)).IsChain (· < ·)) : CollisionFree p := by
  apply collisionFree_of_strict
  simpa only [List.pairwise_map] using (List.isChain_iff_pairwise.mp hs)

end Brent.Paper2.Archive.AmbientChart.Certificates.Canonical
