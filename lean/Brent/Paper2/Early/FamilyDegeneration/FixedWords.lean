import Brent.Paper2.Early.FamilyDegeneration.ValuationFrame
import Brent.Paper2.Early.RationalFamilies.Surface1Data
import Brent.Paper2.Early.RationalFamilies.Surface2Data
import Brent.Paper2.Early.RationalFamilies.Surface3Data
import Brent.Paper2.Early.RationalFamilies.Surface4Data

/-! Bind the fixed-word witnesses to the actual four surface supports,
then transport their integrality through the actual cyclic action. -/
namespace Brent.Paper2.Early.FamilyDegeneration.FixedWords
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.FamilyDegeneration.Frames
open Brent.Paper2.Early.FamilyDegeneration.ValuationFrame
open Brent.Paper2.Early.Invariants
open scoped BigOperators

def support (c : Fin 5) : Finset (Fin 48) :=
  (![∅, Surface1.support, Surface2.support, Surface3.support, Surface4.support] :
    Fin 5 → Finset (Fin 48)) c

def fixedWord (c : Fin 5) (s : Fin 49) : Prop :=
  if h : s.val < 48 then (⟨s.val,h⟩ : Fin 48) ∉ support c
  else (0 : Fin 48) ∉ support c ∧ (1 : Fin 48) ∉ support c

instance (c : Fin 5) (s : Fin 49) : Decidable (fixedWord c s) := by
  unfold fixedWord
  infer_instance

theorem frame_fixed (c : Fin 5) (m : Fin 3) (j : Fin 16) :
    fixedWord c ((frame c m).labels j) := by
  fin_cases c <;> fin_cases m <;> fin_cases j <;> decide +kernel

theorem trace_terms_fixed (c : Fin 5) :
    (0 : Fin 48) ∉ support c ∧ (26 : Fin 48) ∉ support c ∧
    (2 : Fin 48) ∉ support c ∧ (5 : Fin 48) ∉ support c := by
  fin_cases c <;> decide +kernel

section
variable {K : Type*} [Field K]

def cyclicOfDec (P : Dec K) (s : Fin 48) (m : Fin 3) : Mat K :=
  fun i j => if m = 0 then P.u s (i,j) else if m = 1 then P.v s (i,j) else P.w s (j,i)

theorem cyclicOfDec_point (t : K) :
    cyclicOfDec (point family t) = cyclicPoint family t := by
  funext s m
  ext i j
  fin_cases m <;> rfl

theorem fixed_patch (S : Finset (Fin 48)) (P Q : Dec K) (s : Fin 48) (hs : s ∉ S) (m : Fin 3) :
    cyclicOfDec (patch S P Q) s m = cyclicOfDec P s m := by
  ext i j
  fin_cases m <;> simp [cyclicOfDec, patch, hs]

def FixedTable (c : Fin 5) (t : K) (X : Fin 48 → Fin 3 → Mat K) : Prop :=
  ∀ s ∉ support c, ∀ m, X s m = cyclicPoint family t s m

theorem fixedTable_patch (c : Fin 5) (t : K) (Q : Dec K) :
    FixedTable c t (cyclicOfDec (patch (support c) (point family t) Q)) := by
  intro s hs m
  rw [fixed_patch _ _ _ _ hs, cyclicOfDec_point]

theorem loop_fixed (c : Fin 5) (t : K) (X : Fin 48 → Fin 3 → Mat K)
    (hX : FixedTable c t X) (s : Fin 48) (hs : s ∉ support c) (m : Fin 3) :
    loop X s m = cycleLoop family t s m := by
  unfold loop cycleLoop
  rw [hX s hs, hX s hs, hX s hs]

theorem loop_integral (S : Subring K) (X : Fin 48 → Fin 3 → Mat K)
    (hX : ∀ s m, Integral S (X s m)) (s : Fin 48) (m : Fin 3) :
    Integral S (loop X s m) :=
  integral_mul S (integral_mul S (hX s m) (hX s (m+1))) (hX s (m+1+1))

theorem fixed_loop_conj_integral (S : Subring K) (c : Fin 5) (t : K)
    (X : Fin 48 → Fin 3 → Mat K) (hX : FixedTable c t X)
    (G : Fin 3 → (Mat K)ˣ) (l : Fin 48 → Fin 3 → K)
    (hl : ∀ s, ∏ m, l s m = 1)
    (hI : ∀ s m, Integral S (act G l X s m))
    (s : Fin 48) (hs : s ∉ support c) (m : Fin 3) :
    Integral S (conj (G m) (cycleLoop family t s m)) := by
  have e := loop_act G l hl X s m
  rw [loop_fixed c t X hX s hs m] at e
  exact e ▸ loop_integral S _ hI s m

theorem fixed_word_conj_integral (S : Subring K) (c : Fin 5) (t : K)
    (X : Fin 48 → Fin 3 → Mat K) (hX : FixedTable c t X)
    (G : Fin 3 → (Mat K)ˣ) (l : Fin 48 → Fin 3 → K)
    (hl : ∀ s, ∏ m, l s m = 1)
    (hI : ∀ s m, Integral S (act G l X s m))
    (s : Fin 49) (hs : fixedWord c s) (m : Fin 3) :
    Integral S (conj (G m) (word t m s)) := by
  unfold fixedWord at hs
  unfold word
  split_ifs with h
  · exact fixed_loop_conj_integral S c t X hX G l hl hI _ (by simpa [h] using hs) m
  · have e : (0 : Fin 48) ∉ support c ∧ (1 : Fin 48) ∉ support c := by simpa [h] using hs
    rw [conj_mul]
    exact integral_mul S
      (fixed_loop_conj_integral S c t X hX G l hl hI 0 e.1 m)
      (fixed_loop_conj_integral S c t X hX G l hl hI 1 e.2 m)

theorem fixed_pair_trace_integral (S : Subring K) (c : Fin 5) (t : K)
    (X : Fin 48 → Fin 3 → Mat K) (hX : FixedTable c t X)
    (G : Fin 3 → (Mat K)ˣ) (l : Fin 48 → Fin 3 → K)
    (hl : ∀ s, ∏ m, l s m = 1)
    (hI : ∀ s m, Integral S (act G l X s m))
    (s r : Fin 48) (hs : s ∉ support c) (hr : r ∉ support c) :
    Matrix.trace (cycleLoop family t s 2 * cycleLoop family t r 2) ∈ S := by
  have e := pairTrace_act G l hl X s r 2
  unfold pairTrace at e
  rw [loop_fixed c t X hX s hs 2, loop_fixed c t X hX r hr 2] at e
  exact e ▸ integral_trace S (integral_mul S (loop_integral S _ hI s 2)
    (loop_integral S _ hI r 2))

/-- For every one of the five actual families, the fixed-term
invariants force t to be a unit and every vertex gauge to be
homothetic to an invertible integral matrix. This theorem is an
arbitrary valuation-arc statement, not a generic-point determinant
claim. The hypotheses on X bind it to the actual fixed factors. -/
theorem t_unit_and_gauges (R : ValuationSubring K) (c : Fin 5) (t : K)
    (ht : t ≠ 0) (h2 : (2 : K) ≠ 0) (h2i : (2 : K)⁻¹ ∈ R)
    (X : Fin 48 → Fin 3 → Mat K) (hX : FixedTable c t X)
    (G : Fin 3 → (Mat K)ˣ) (l : Fin 48 → Fin 3 → K)
    (hl : ∀ s, ∏ m, l s m = 1)
    (hI : ∀ s m, Integral R.toSubring (act G l X s m)) :
    (t ∈ R ∧ t⁻¹ ∈ R) ∧ ∀ m : Fin 3, ∃ a : K, a ≠ 0 ∧
      Integral R.toSubring (a⁻¹ • (G m : Mat K)) ∧
      Integral R.toSubring (a • (↑(G m)⁻¹ : Mat K)) := by
  obtain ⟨h0,h26,h2f,h5⟩ := trace_terms_fixed c
  have hz := fixed_pair_trace_integral R.toSubring c t X hX G l hl hI 0 26 h0 h26
  have hi := fixed_pair_trace_integral R.toSubring c t X hX G l hl hI 2 5 h2f h5
  rw [Brent.Paper2.Early.FamilyDegeneration.Lwh.fixed_trace_zero t ht h2] at hz
  rw [Brent.Paper2.Early.FamilyDegeneration.Lwh.fixed_trace_infinity t ht h2] at hi
  have hunit := parameter_unit R.toSubring t ht h2 h2i hz hi
  refine ⟨hunit, ?_⟩
  intro m
  apply gauge_homothety
  intro i
  apply frame_integral_units R.toSubring c m t ht h2 hunit.1 hunit.2 h2i (G m) _ i
  intro j
  exact fixed_word_conj_integral R.toSubring c t X hX G l hl hI _ (frame_fixed c m j) m

end
end Brent.Paper2.Early.FamilyDegeneration.FixedWords
