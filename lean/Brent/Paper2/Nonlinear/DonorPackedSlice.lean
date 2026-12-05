import Brent.Paper2.Nonlinear.DonorPackedTree

/-! Proof-backed (z,w) slice majorants. This computes only the projected
absolute-coefficient polynomial, never the six-variable raw expansion.
The proof-only raw expansion below establishes the majorant. Each
coefficient is bounded by the total absolute mass of its own slice.
No uniqueness or ordering assumption is made about sparse lists. -/

namespace Brent.Paper2.Nonlinear.DonorPackedSlice
open Brent.Paper2.Archive
open DonorPackedSoundness
open DonorPackedTree (Tree)
open DonorSparseInteger (Exponent Term)
set_option Elab.async false

private theorem formal_eq_denote (p : S) :
    formal p = DonorSparseInteger.denote (MvPolynomial.X : Fin 6 → P) p := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom P)
      (MvPolynomial.X : Fin 6 → P) = RingHom.id P := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [MvPolynomial.hom_C]
    · intro i
      simp
  simpa only [h, RingHom.id_apply] using
    eval_formal (MvPolynomial.X : Fin 6 → P) p

private theorem formal_append (p q : S) :
    formal (p ++ q) = formal p + formal q := by
  simp only [formal_eq_denote, DonorSparseInteger.denote_append]

private theorem formal_normalize (p : S) :
    formal (DonorSparseInteger.normalize p) = formal p := by
  simp only [formal_eq_denote, DonorSparseInteger.denote_normalize]

private theorem formal_merge (p q : S) :
    formal (DonorSparseInteger.mergeAdd p q) = formal p + formal q := by
  simp only [formal_eq_denote, DonorSparseInteger.denote_mergeAdd]

private theorem formal_mul (p q : S) :
    formal (DonorSparseInteger.mul p q) = formal p * formal q := by
  simp only [formal_eq_denote, DonorSparseInteger.denote_mul]

private theorem formal_rawMul (p q : S) :
    formal (DonorSparseInteger.rawMul p q) = formal p * formal q := by
  simp only [formal_eq_denote, DonorSparseInteger.denote_rawMul]

def projectExp (e : Exponent) : Exponent :=
  ⟨0, 0, e.c, e.d, 0, 0⟩

noncomputable def projectIndex (d : E) : E :=
  exponent ⟨0, 0, d 2, d 3, 0, 0⟩

def projectTerm (t : Term) : Term :=
  DonorSparseInteger.mkTerm (projectExp t.exponent) |t.coeff|

private theorem projectIndex_exp (e : Exponent) :
    projectIndex (exponent e) = exponent (projectExp e) := by
  simp [projectIndex, projectExp, vector]

private theorem projectTerm_neg (t : Term) :
    projectTerm {t with coeff := -t.coeff} = projectTerm t := by
  simp [projectTerm, abs_neg]

private theorem projectTerm_mul (t u : Term) :
    projectTerm (DonorSparseInteger.mulTerm t u) =
      DonorSparseInteger.mulTerm (projectTerm t) (projectTerm u) := by
  cases t with
  | mk et kt ct =>
    cases u with
    | mk eu ku cu =>
      cases et
      cases eu
      simp [projectTerm, projectExp, DonorSparseInteger.mkTerm,
        DonorSparseInteger.mulTerm, DonorSparseInteger.addExp,
        DonorSparseInteger.exponentKey, abs_mul] <;> omega

private theorem project_neg (p : S) :
    (DonorSparseInteger.neg p).map projectTerm = p.map projectTerm := by
  simp [DonorSparseInteger.neg, List.map_map, Function.comp_def, projectTerm_neg]

private theorem project_rawMul (p q : S) :
    (DonorSparseInteger.rawMul p q).map projectTerm =
      DonorSparseInteger.rawMul (p.map projectTerm) (q.map projectTerm) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change ((q.map (DonorSparseInteger.mulTerm t) ++
      DonorSparseInteger.rawMul p q).map projectTerm) =
      (q.map projectTerm).map (DonorSparseInteger.mulTerm (projectTerm t)) ++
      DonorSparseInteger.rawMul (p.map projectTerm) (q.map projectTerm)
    simp only [List.map_append, ih, List.map_map, Function.comp_def, projectTerm_mul]

private theorem projectTerm_coeff_nonneg (t : Term) (d : E) :
    0 ≤ (formalTerm (projectTerm t)).coeff d := by
  simp only [formalTerm, MvPolynomial.coeff_monomial]
  split <;> simp [projectTerm, DonorSparseInteger.mkTerm]

theorem coeff_abs_le_slice (p : S) (d : E) :
    |(formal p).coeff d| ≤ (formal (p.map projectTerm)).coeff (projectIndex d) := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [formal_cons, List.map_cons, MvPolynomial.coeff_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    by_cases h : exponent t.exponent = d
    · rw [← h, projectIndex_exp]
      simp [formalTerm, MvPolynomial.coeff_monomial, projectTerm,
        DonorSparseInteger.mkTerm]
    · simp only [formalTerm, MvPolynomial.coeff_monomial, if_neg h, abs_zero]
      exact projectTerm_coeff_nonneg t (projectIndex d)

def profile : Tree → S
  | .leaf p => DonorSparseInteger.normalize (p.map projectTerm)
  | .add a b | .sub a b =>
    DonorSparseInteger.mergeAdd (profile a) (profile b)
  | .mul a b => DonorSparseInteger.mul (profile a) (profile b)

theorem profile_sound (t : Tree) :
    formal (profile t) = formal ((DonorPackedTree.raw t).map projectTerm) := by
  induction t with
  | leaf p => simp only [profile, DonorPackedTree.raw, formal_normalize]
  | add a b ha hb =>
    simp only [profile, DonorPackedTree.raw, List.map_append, formal_merge,
      formal_append, ha, hb]
  | sub a b ha hb =>
    simp only [profile, DonorPackedTree.raw, List.map_append, project_neg,
      formal_merge, formal_append, ha, hb]
  | mul a b ha hb =>
    simp only [profile, DonorPackedTree.raw, project_rawMul, formal_mul,
      formal_rawMul, ha, hb]

private theorem exponent_eq_iff (a b : Exponent) :
    exponent a = exponent b ↔ a = b := by
  constructor
  · intro h
    have h0 : a.a = b.a := by simpa [vector] using congrArg (fun d : E => d 0) h
    have h1 : a.b = b.b := by simpa [vector] using congrArg (fun d : E => d 1) h
    have h2 : a.c = b.c := by simpa [vector] using congrArg (fun d : E => d 2) h
    have h3 : a.d = b.d := by simpa [vector] using congrArg (fun d : E => d 3) h
    have h4 : a.e = b.e := by simpa [vector] using congrArg (fun d : E => d 4) h
    have h5 : a.f = b.f := by simpa [vector] using congrArg (fun d : E => d 5) h
    cases a
    cases b
    simp_all
  · rintro rfl
    rfl

/-- Coefficients are summed across the entire list, even if a sparse
representation contains repeated or colliding keys. -/
def coefficient (e : Exponent) : S → ℤ
  | [] => 0
  | t :: ts => if t.exponent = e then t.coeff + coefficient e ts else coefficient e ts

theorem coefficient_sound (e : Exponent) (p : S) :
    coefficient e p = (formal p).coeff (exponent e) := by
  induction p with
  | nil => simp [coefficient]
  | cons t p ih =>
    by_cases h : t.exponent = e
    · simp [coefficient, formalTerm, MvPolynomial.coeff_monomial, h, ih]
    · simp [coefficient, formalTerm, MvPolynomial.coeff_monomial,
        exponent_eq_iff, h, ih]

def peakOn (p : S) : S → ℤ
  | [] => 0
  | t :: ts => max |coefficient t.exponent p| (peakOn p ts)

def peak (p : S) : ℤ := peakOn p p

private theorem peakOn_nonneg (p q : S) : 0 ≤ peakOn p q := by
  induction q with
  | nil => simp [peakOn]
  | cons t q ih =>
    exact (abs_nonneg _).trans (le_max_left _ _)

private theorem coeff_le_peakOn (p q : S) (t : Term) (h : t ∈ q) :
    |coefficient t.exponent p| ≤ peakOn p q := by
  induction q with
  | nil => simp at h
  | cons u q ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst u
      exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem coeff_le_peak (p : S) (d : E) :
    |(formal p).coeff d| ≤ peak p := by
  by_cases h : d ∈ (formal p).support
  · obtain ⟨t, ht, he⟩ := support_has_term p d h
    rw [← he, ← coefficient_sound]
    exact coeff_le_peakOn p p t ht
  · have hz : (formal p).coeff d = 0 := by
      simpa [MvPolynomial.mem_support_iff] using h
    rw [hz, abs_zero]
    exact peakOn_nonneg p p

private theorem formal_neg (p : S) :
    formal (DonorSparseInteger.neg p) = -formal p := by
  simp only [formal_eq_denote, DonorSparseInteger.denote_neg]

/-- One factor's L1 bound times the other factor's uniform coefficient
bound controls every coefficient of their product. This argument is
about the original polynomial, not a sampled numerical value. -/
private theorem coeff_product_bound (p : S) (q : P) (d : E) (M : ℤ)
    (hM : 0 ≤ M) (hq : ∀ e : E, |q.coeff e| ≤ M) :
    |(formal p * q).coeff d| ≤ l1 p * M := by
  classical
  induction p with
  | nil => simp [l1]
  | cons t p ih =>
    rw [formal_cons, add_mul, MvPolynomial.coeff_add]
    have ht : |(formalTerm t * q).coeff d| ≤ |t.coeff| * M := by
      rw [formalTerm, MvPolynomial.coeff_monomial_mul']
      split
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)
      · rw [abs_zero]
        exact mul_nonneg (abs_nonneg _) hM
    change |(formalTerm t * q).coeff d + (formal p * q).coeff d| ≤
      (|t.coeff| + l1 p) * M
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add ht ih)

def uniformPeak : Tree → ℤ
  | .leaf p => peak p
  | .add a b | .sub a b => uniformPeak a + uniformPeak b
  | .mul a b => min (DonorPackedTree.mass a * uniformPeak b)
      (uniformPeak a * DonorPackedTree.mass b)

theorem uniformPeak_sound (t : Tree) (d : E) :
    |(formal (DonorPackedTree.raw t)).coeff d| ≤ uniformPeak t := by
  induction t generalizing d with
  | leaf p => exact coeff_le_peak p d
  | add a b ha hb =>
    rw [DonorPackedTree.raw, formal_append, MvPolynomial.coeff_add, uniformPeak]
    exact (abs_add_le _ _).trans (add_le_add (ha d) (hb d))
  | sub a b ha hb =>
    rw [DonorPackedTree.raw, formal_append, formal_neg,
      MvPolynomial.coeff_add, MvPolynomial.coeff_neg, uniformPeak]
    exact (abs_add_le _ _).trans (add_le_add (ha d) (by simpa only [abs_neg] using hb d))
  | mul a b ha hb =>
    rw [DonorPackedTree.raw, formal_rawMul, uniformPeak]
    apply le_min
    · rw [DonorPackedTree.mass_eq]
      exact coeff_product_bound _ _ d _ ((abs_nonneg _).trans (hb 0)) hb
    · rw [mul_comm (formal (DonorPackedTree.raw a)), mul_comm (uniformPeak a),
        DonorPackedTree.mass_eq]
      exact coeff_product_bound _ _ d _ ((abs_nonneg _).trans (ha 0)) ha

/-- Combine the L1/L-infinity convolution bound with the independent
(z,w)-slice mass bound. Taking the minimum preserves soundness. -/
def bound (t : Tree) : ℤ :=
  min (uniformPeak t) (peak (profile t))

theorem bound_sound (t : Tree) (d : E) :
    |(formal (DonorPackedTree.raw t)).coeff d| ≤ bound t := by
  apply le_min
  · exact uniformPeak_sound t d
  · have h := coeff_abs_le_slice (DonorPackedTree.raw t) d
    rw [← profile_sound t] at h
    exact h.trans ((le_abs_self _).trans (coeff_le_peak _ _))

/-- The slice bound changes only the radix, never the original residual.
The checker requires the strict bound and support-box injection. -/
def bits (t : Tree) : Nat := max 1 ((bound t).natAbs.log2 + 1)
def radix (t : Tree) : ℤ := 2 ^ bits t

def check (t : Tree) : Bool :=
  let B := radix t
  decide (1 < B ∧ bound t < B ∧
    WidthOK (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi) &&
      decide ((DonorPackedTree.packedBits (bits t) t).value = 0)

theorem evaluate_zero_of_check {R : Type*} [CommRing R]
    (x : Fin 6 → R) (t : Tree) (h : check t = true) :
    DonorPackedTree.evaluate x t = 0 := by
  have hh : (1 < radix t ∧ bound t < radix t ∧
      WidthOK (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi) ∧
      (DonorPackedTree.packed (radix t) t).value = 0 := by
    simpa [check, Bool.and_eq_true, DonorPackedTree.packedBits_eq, radix] using h
  have hz : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates (radix t))
      (formal (DonorPackedTree.raw t)) = 0 := by
    have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext n; simp
    rw [← hid, eval_formal, DonorPackedTree.evaluate_raw,
      ← DonorPackedTree.unpack_packed]
    simp [DonorPackedTree.unpack, hh.2]
  have hf := zero_of_packed (formal (DonorPackedTree.raw t)) (radix t)
    hh.1.1 (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi
    hh.1.2.2 (DonorPackedTree.support_in_box t)
    (fun d _ => (bound_sound t d).trans_lt hh.1.2.1) hz
  have he := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) hf
  simpa only [eval_formal, DonorPackedTree.evaluate_raw, map_zero] using he

end Brent.Paper2.Nonlinear.DonorPackedSlice
