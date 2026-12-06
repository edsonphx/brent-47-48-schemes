import Brent.Paper2.Early.FamilyDegeneration.LoopFrames
import Brent.Paper2.Early.FamilyDegeneration.LwhWitnesses
import Brent.Paper2.Early.Invariants
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! The valuation-ring part of the boundary argument, without a
discreteness assumption. A smallest-valuation matrix entry replaces
the principal fractional ideal argument: after dividing a gauge by
that entry, integrality of conjugated matrix units recovers every entry
of its inverse. -/
namespace Brent.Paper2.Early.FamilyDegeneration.ValuationFrame
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.FamilyDegeneration.Frames
open scoped BigOperators

section
variable {K : Type*} [Field K]
abbrev Mat (K : Type*) := Matrix (Fin 4) (Fin 4) K

def Integral (S : Subring K) (A : Mat K) : Prop := ∀ i j, A i j ∈ S

theorem integral_mul (S : Subring K) {A B : Mat K}
    (ha : Integral S A) (hb : Integral S B) : Integral S (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact S.sum_mem (fun k _ => S.mul_mem (ha i k) (hb k j))

theorem integral_trace (S : Subring K) {A : Mat K}
    (ha : Integral S A) : Matrix.trace A ∈ S := by
  unfold Matrix.trace Matrix.diag
  exact S.sum_mem (fun i _ => ha i i)

theorem integral_smul (S : Subring K) {A : Mat K} {a : K}
    (ha : a ∈ S) (hA : Integral S A) : Integral S (a • A) := by
  intro i j
  exact S.mul_mem ha (hA i j)

theorem integral_sum (S : Subring K) {ι : Type*} [Fintype ι] (A : ι → Mat K)
    (h : ∀ i, Integral S (A i)) : Integral S (∑ i, A i) := by
  intro a b
  rw [Matrix.sum_apply]
  exact S.sum_mem (fun i _ => h i a b)

def conj (G : (Mat K)ˣ) (A : Mat K) : Mat K :=
  (G : Mat K) * A * (↑G⁻¹ : Mat K)

theorem conj_mul (G : (Mat K)ˣ) (A B : Mat K) :
    conj G (A*B) = conj G A * conj G B := by
  unfold conj
  simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem conj_sum_smul {ι : Type*} [Fintype ι] (G : (Mat K)ˣ)
    (c : ι → K) (A : ι → Mat K) :
    conj G (∑ i, c i • A i) = ∑ i, c i • conj G (A i) := by
  unfold conj
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem frame_integral_units (S : Subring K) (c : Fin 5) (m : Fin 3)
    (t : K) (ht : t ≠ 0) (h2 : (2 : K) ≠ 0) (htr : t ∈ S)
    (hti : t⁻¹ ∈ S) (h2i : (2 : K)⁻¹ ∈ S)
    (G : (Mat K)ˣ)
    (h : ∀ j : Fin 16, Integral S (conj G (word t m ((frame c m).labels j))))
    (i : Fin 16) : Integral S (conj G (matrixUnit i)) := by
  rw [← matrixUnit_combination c m t ht h2 i, conj_sum_smul]
  apply integral_sum
  intro j
  exact integral_smul S (coefficient_mem S _ t ht h2 htr hti h2i i j) (h j)

theorem index_eq (a b i j : Fin 4) :
    index a b = index i j ↔ a = i ∧ b = j := by
  constructor
  · intro h
    have e := congrArg entry h
    rw [entry_index, entry_index] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem conj_matrixUnit_entry (G : (Mat K)ˣ) (a b i j : Fin 4) :
    conj G (matrixUnit (index a b)) i j = (G : Mat K) i a * (↑G⁻¹ : Mat K) b j := by
  classical
  have e (k : Fin 4) : ((G : Mat K)*matrixUnit (index a b)) i k =
      if b = k then (G : Mat K) i a else 0 := by
    by_cases hk : b = k
    · subst k
      simp [Matrix.mul_apply, matrixUnit, index_eq, mul_ite]
    · simp [Matrix.mul_apply, matrixUnit, index_eq, hk]
  unfold conj
  rw [Matrix.mul_apply]
  simp only [e, ite_mul, zero_mul]
  simp

/-- For a finite nonzero set, a member can divide every member in the
valuation subring. This needs only the total valuation divisibility
property, so covers ramified valuation arcs as well. -/
theorem finite_scale (R : ValuationSubring K) (A : Finset K)
    (h : ∃ x ∈ A, x ≠ 0) :
    ∃ c ∈ A, c ≠ 0 ∧ ∀ x ∈ A, x/c ∈ R := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at h
  | @insert a B ha ih =>
    by_cases hB : ∃ x ∈ B, x ≠ 0
    · obtain ⟨c,hc,hc0,hall⟩ := ih hB
      by_cases hac : a/c ∈ R
      · refine ⟨c, Finset.mem_insert_of_mem hc, hc0, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hac
        · exact hall x hx
      · have ha0 : a ≠ 0 := by
          intro e
          apply hac
          rw [e, zero_div]
          exact R.zero_mem
        have hca : c/a ∈ R := by
          have e := (R.mem_or_inv_mem (a/c)).resolve_left hac
          rwa [inv_div] at e
        refine ⟨a, Finset.mem_insert_self _ _, ha0, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa [ha0] using R.one_mem
        · have e : x/a = (x/c)*(c/a) := by
            field_simp [ha0,hc0]
          rw [e]
          exact R.mul_mem _ _ (hall x hx) hca
    · have ha0 : a ≠ 0 := by
        obtain ⟨x,hx,hx0⟩ := h
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hx0
        · exact False.elim (hB ⟨x,hx,hx0⟩)
      refine ⟨a, Finset.mem_insert_self _ _, ha0, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simpa [ha0] using R.one_mem
      · have hx0 : x = 0 := by
          by_contra hn
          exact hB ⟨x,hx,hn⟩
        rw [hx0,zero_div]
        exact R.zero_mem

theorem gauge_nonzero_entry (G : (Mat K)ˣ) :
    ∃ p : Fin 4 × Fin 4, (G : Mat K) p.1 p.2 ≠ 0 := by
  by_contra! h
  have hz : (G : Mat K) = 0 := by
    ext i j
    exact h (i,j)
  have e : (G : Mat K) * (↑G⁻¹ : Mat K) = 1 := by
    exact Units.mul_inv G
  rw [hz,zero_mul] at e
  exact zero_ne_one e

/-- The actual gauge is homothetic to an integral invertible matrix.
The two displayed matrices are mutually inverse over K and both have
entries in the valuation ring. -/
theorem gauge_homothety (R : ValuationSubring K) (G : (Mat K)ˣ)
    (h : ∀ k : Fin 16, Integral R.toSubring (conj G (matrixUnit k))) :
    ∃ c : K, c ≠ 0 ∧ Integral R.toSubring (c⁻¹ • (G : Mat K)) ∧
      Integral R.toSubring (c • (↑G⁻¹ : Mat K)) := by
  classical
  let A : Finset K := Finset.univ.image (fun p : Fin 4 × Fin 4 => (G : Mat K) p.1 p.2)
  obtain ⟨p,hp⟩ := gauge_nonzero_entry G
  have hA : ∃ x ∈ A, x ≠ 0 :=
    ⟨(G : Mat K) p.1 p.2, Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hp⟩
  obtain ⟨c,hc,hc0,hall⟩ := finite_scale R A hA
  obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hc
  refine ⟨c,hc0,?_,?_⟩
  · intro i j
    have e := hall ((G : Mat K) i j) (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
    simpa [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using e
  · intro i j
    have e := h (index q.2 i) q.1 j
    rw [conj_matrixUnit_entry, hq] at e
    simpa only [Matrix.smul_apply, smul_eq_mul] using e

theorem homothety_inverse (G : (Mat K)ˣ) (c : K) (hc : c ≠ 0) :
    (c⁻¹ • (G : Mat K)) * (c • (↑G⁻¹ : Mat K)) = 1 ∧
    (c • (↑G⁻¹ : Mat K)) * (c⁻¹ • (G : Mat K)) = 1 := by
  constructor
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
    exact congrArg Units.val (mul_inv_cancel G)
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
    exact Units.inv_mul G

/-- A pair of integral trace invariants with opposite poles forces the
parameter and its inverse to be integral. -/
theorem parameter_unit (S : Subring K) (t : K) (ht : t ≠ 0)
    (h2 : (2 : K) ≠ 0) (h2i : (2 : K)⁻¹ ∈ S)
    (h0 : -1/(4*t) ∈ S) (hi : 4*t ∈ S) : t ∈ S ∧ t⁻¹ ∈ S := by
  have h4 : (4 : K) ≠ 0 := by
    simpa only [show (2 : K)^2 = 4 by ring] using pow_ne_zero 2 h2
  have h4i : (4 : K)⁻¹ ∈ S := by
    rw [← show (2 : K)^2 = 4 by ring, inv_pow]
    exact S.pow_mem h2i 2
  constructor
  · have e : (4 : K)⁻¹ * (4*t) = t := by
      field_simp [h4]
    exact e ▸ S.mul_mem h4i hi
  · have e : (-4 : K) * (-1/(4*t)) = t⁻¹ := by
      field_simp [h4,ht] <;> ring
    exact e ▸ S.mul_mem (S.neg_mem (S.natCast_mem 4)) h0

/-- Unit loop trace detects integrality of a term scalar, without
choosing a primitive coordinate. This is useful after normalizing the
three vertex gauges. -/
theorem scalar_integral_of_unit_trace (S : Subring K) (a : K) (A B C : Mat K)
    (ha : Integral S (a • A)) (hb : Integral S B) (hc : Integral S C)
    (hu : (Matrix.trace (A*B*C))⁻¹ ∈ S)
    (hunit : Matrix.trace (A*B*C) ≠ 0) : a ∈ S := by
  have e := integral_trace S (integral_mul S (integral_mul S ha hb) hc)
  simp only [Matrix.smul_mul, trace_smul'] at e
  have q := S.mul_mem e hu
  simpa only [mul_assoc, mul_inv_cancel₀ hunit, mul_one] using q

theorem scalars_unit (S : Subring K) (a b c : K)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (h : a*b*c = 1) :
    a⁻¹ ∈ S ∧ b⁻¹ ∈ S ∧ c⁻¹ ∈ S := by
  have ha0 : a ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_mul] at h
    exact zero_ne_one h
  have hb0 : b ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_mul] at h
    exact zero_ne_one h
  have hc0 : c ≠ 0 := by
    intro e
    rw [e,mul_zero] at h
    exact zero_ne_one h
  have ea : a⁻¹ = b*c := by
    apply mul_left_cancel₀ ha0
    rw [mul_inv_cancel₀ ha0, ← mul_assoc, h]
  have eb : b⁻¹ = a*c := by
    apply mul_left_cancel₀ hb0
    rw [mul_inv_cancel₀ hb0, ← mul_assoc, mul_comm b a, h]
  have ec : c⁻¹ = a*b := by
    apply mul_left_cancel₀ hc0
    rw [mul_inv_cancel₀ hc0, mul_comm c _, h]
  exact ⟨ea.symm ▸ S.mul_mem hb hc, eb.symm ▸ S.mul_mem ha hc, ec.symm ▸ S.mul_mem ha hb⟩

end
end Brent.Paper2.Early.FamilyDegeneration.ValuationFrame
