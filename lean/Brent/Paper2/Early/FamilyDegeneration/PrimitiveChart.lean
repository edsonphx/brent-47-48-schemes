import Brent.Paper2.Early.FamilyDegeneration.Coefficient

/-! Low-degree projective normalization of the four actual charts.
Every finite term tensor has the form P0⊗P1⊗P2 / q(h). This removes
canceled denominator factors before valuation analysis. -/
namespace Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

def core : Fin 16 → Fin 48 :=
  ![3,16,33,39,8,24,27,34,11,18,21,31,14,37,43,47]

def entry (k : Fin 16) : Entry :=
  (⟨k.val/4, by omega⟩, ⟨k.val%4, by omega⟩)

def modePair (p : Fin 3) : Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)] p

def powCoeffs (p : Coeffs) : ℕ → Coeffs
  | 0 => [1]
  | n+1 => mul (powCoeffs p n) p

theorem eval_powCoeffs {K : Type*} [CommRing K] (t : K) (p : Coeffs) (n : ℕ) :
    eval t (powCoeffs p n) = eval t p ^ n := by
  induction n with
  | zero => simp [powCoeffs,eval]
  | succ n ih => simp [powCoeffs,eval_mul,ih,pow_succ]

structure PrimitiveWitness where
  i : Fin 16
  j : Fin 16
  u : Coeffs
  v : Coeffs
  constant : ℤ

structure WedgeChoice where
  second : Bool
  a : Fin 16
  b : Fin 16

structure PairWitness where
  first : WedgeChoice
  second : WedgeChoice
  u : Coeffs
  v : Coeffs
  constant : ℤ
  power : ℕ

def defaultChoice : WedgeChoice := ⟨false,0,0⟩
def defaultPair : PairWitness := ⟨defaultChoice,defaultChoice,[],[],0,0⟩

structure Data where
  family : Family
  divisor : Fin 16 → Fin 3 → Coeffs
  primitive : Fin 16 → Fin 3 → Fin 16 → Coeffs
  q : Fin 16 → Coeffs
  degree : Fin 16 → Fin 3 → ℕ
  qDegree : Fin 16 → ℕ
  bad : Coeffs
  badTerm : Fin 16
  badScale : ℤ
  primitiveWitness : Fin 16 → Fin 3 → PrimitiveWitness
  pairWitness : Fin 16 → Fin 16 → Fin 3 → PairWitness
  leadWitness : Fin 16 → Fin 3 → Fin 16
  infinityWitness : Fin 16 → Fin 16 → Fin 3 → WedgeChoice
  finiteInfinity : Bool
  infinityPole : Fin 16

def selectedMode (p : Fin 3) (w : WedgeChoice) : Fin 3 :=
  if w.second then (modePair p).2 else (modePair p).1

def wedge (D : Data) (s r : Fin 16) (m : Fin 3) (a b : Fin 16) : Coeffs :=
  sub (mul (D.primitive s m a) (D.primitive r m b))
      (mul (D.primitive s m b) (D.primitive r m a))

/-- Homogenization on the reciprocal chart, padded to the common
degree of the factor vector. -/
def reverseHom : ℕ → Coeffs → Coeffs
  | 0, p => [p.headD 0]
  | n+1, [] => []
  | n+1, a :: p => add (monomial (n+1) a) (reverseHom n p)

theorem eval_reverseHom {K : Type*} [Field K] (u : K) (hu : u ≠ 0)
    (n : ℕ) (p : Coeffs) (hp : p.length ≤ n+1) :
    eval u (reverseHom n p) = u^n * eval u⁻¹ p := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [reverseHom,eval]
    | cons a p =>
      have hnil : p = [] := by
        cases p with
        | nil => rfl
        | cons b bs =>
          simp only [List.length_cons] at hp
          omega
      subst p
      simp [reverseHom,eval]
  | succ n ih =>
    cases p with
    | nil => simp [reverseHom,eval]
    | cons a p =>
      have hp' : p.length ≤ n+1 := by simp at hp; omega
      rw [reverseHom,eval_add,eval_monomial,ih p hp']
      simp only [eval,pow_succ]
      field_simp [hu] <;> ring

def lead (D : Data) (s : Fin 16) (m : Fin 3) (a : Fin 16) : ℤ :=
  eval 0 (reverseHom (D.degree s m) (D.primitive s m a))

def leadWedge (D : Data) (s r : Fin 16) (m : Fin 3) (a b : Fin 16) : ℤ :=
  lead D s m a * lead D r m b - lead D s m b * lead D r m a

def totalDegree (D : Data) (s : Fin 16) : ℕ :=
  D.degree s 0 + D.degree s 1 + D.degree s 2

def factorCheck (D : Data) (s : Fin 16) (m : Fin 3) (a : Fin 16) : Prop :=
  equalCheck (factor D.family m (entry a) (core s))
    (mul (D.divisor s m) (D.primitive s m a)) = true

def weightCheck (D : Data) (s : Fin 16) : Prop :=
  equalCheck (mul (mul (mul (D.divisor s 0) (D.divisor s 1)) (D.divisor s 2)) (D.q s))
    (powCoeffs D.family.den 3) = true

def primitiveCheck (D : Data) (s : Fin 16) (m : Fin 3) : Prop :=
  let w := D.primitiveWitness s m
  equalCheck (add (mul (D.primitive s m w.i) w.u) (mul (D.primitive s m w.j) w.v))
      [w.constant] = true ∧ w.constant ≠ 0

def pairCheck (D : Data) (s r : Fin 16) (p : Fin 3) : Prop :=
  let w := D.pairWitness s r p
  equalCheck (add (mul (wedge D s r (selectedMode p w.first) w.first.a w.first.b) w.u)
    (mul (wedge D s r (selectedMode p w.second) w.second.a w.second.b) w.v))
    (scale w.constant (powCoeffs D.bad w.power)) = true ∧ w.constant ≠ 0

def badCheck (D : Data) : Prop :=
  equalCheck (D.q D.badTerm) (scale D.badScale D.bad) = true ∧ D.badScale ≠ 0

def degreeCheck (D : Data) (s : Fin 16) (m : Fin 3) (a : Fin 16) : Prop :=
  (D.primitive s m a).length ≤ D.degree s m+1

def qDegreeCheck (D : Data) (s : Fin 16) : Prop :=
  (D.q s).length ≤ D.qDegree s+1 ∧
  eval (0 : ℤ) (reverseHom (D.qDegree s) (D.q s)) ≠ 0

def leadingCheck (D : Data) (s : Fin 16) (m : Fin 3) : Prop :=
  lead D s m (D.leadWitness s m) ≠ 0

def infinityCheck (D : Data) (s r : Fin 16) (p : Fin 3) : Prop :=
  let w := D.infinityWitness s r p
  leadWedge D s r (selectedMode p w) w.a w.b ≠ 0

instance (D : Data) (s : Fin 16) (m : Fin 3) (a : Fin 16) : Decidable (factorCheck D s m a) := by
  unfold factorCheck; infer_instance
instance (D : Data) (s : Fin 16) : Decidable (weightCheck D s) := by
  unfold weightCheck; infer_instance
instance (D : Data) (s : Fin 16) (m : Fin 3) : Decidable (primitiveCheck D s m) := by
  unfold primitiveCheck; infer_instance
instance (D : Data) (s r : Fin 16) (p : Fin 3) : Decidable (pairCheck D s r p) := by
  unfold pairCheck; infer_instance
instance (D : Data) : Decidable (badCheck D) := by
  unfold badCheck; infer_instance
instance (D : Data) (s : Fin 16) (m : Fin 3) (a : Fin 16) : Decidable (degreeCheck D s m a) := by
  unfold degreeCheck; infer_instance
instance (D : Data) (s : Fin 16) : Decidable (qDegreeCheck D s) := by
  unfold qDegreeCheck; infer_instance
instance (D : Data) (s : Fin 16) (m : Fin 3) : Decidable (leadingCheck D s m) := by
  unfold leadingCheck; infer_instance
instance (D : Data) (s r : Fin 16) (p : Fin 3) : Decidable (infinityCheck D s r p) := by
  unfold infinityCheck; infer_instance

structure Certified (D : Data) : Prop where
  factors : ∀ s m a, factorCheck D s m a
  weights : ∀ s, weightCheck D s
  primitive : ∀ s m, primitiveCheck D s m
  pairs : ∀ s r, s < r → ∀ p, pairCheck D s r p
  bad : badCheck D
  degrees : ∀ s m a, degreeCheck D s m a
  qDegrees : ∀ s, qDegreeCheck D s
  leading : ∀ s m, leadingCheck D s m
  finiteDegree : D.finiteInfinity = true → ∀ s, totalDegree D s = D.qDegree s
  infinitePole : D.finiteInfinity = false → D.qDegree D.infinityPole < totalDegree D D.infinityPole
  infinityPairs : D.finiteInfinity = true → ∀ s r, s < r → ∀ p, infinityCheck D s r p

section
variable {K : Type*} [Field K] [CharZero K]

def coord (D : Data) (h : K) (s : Fin 16) (m : Fin 3) (a : Fin 16) : K :=
  eval h (factor D.family m (entry a) (core s)) / eval h D.family.den

def primCoord (D : Data) (h : K) (s : Fin 16) (m : Fin 3) (a : Fin 16) : K :=
  eval h (D.primitive s m a)

def term (D : Data) (h : K) (s : Fin 16) (a b c : Fin 16) : K :=
  coord D h s 0 a * coord D h s 1 b * coord D h s 2 c

def primTerm (D : Data) (h : K) (s : Fin 16) (a b c : Fin 16) : K :=
  primCoord D h s 0 a * primCoord D h s 1 b * primCoord D h s 2 c

theorem factor_identity (D : Data) (C : Certified D) (h : K) (s : Fin 16)
    (m : Fin 3) (a : Fin 16) (hd : eval h D.family.den ≠ 0) :
    coord D h s m a =
      (eval h (D.divisor s m) / eval h D.family.den) * primCoord D h s m a := by
  have e := equal_sound h _ _ (C.factors s m a)
  rw [eval_mul] at e
  unfold coord primCoord
  rw [e]
  field_simp [hd] <;> ring

theorem weight_identity (D : Data) (C : Certified D) (h : K) (s : Fin 16) :
    eval h (D.divisor s 0) * eval h (D.divisor s 1) * eval h (D.divisor s 2) *
      eval h (D.q s) = eval h D.family.den ^ 3 := by
  have e := equal_sound h _ _ (C.weights s)
  simpa only [eval_mul,eval_powCoeffs] using e

theorem q_nonzero (D : Data) (C : Certified D) (h : K) (s : Fin 16)
    (hd : eval h D.family.den ≠ 0) : eval h (D.q s) ≠ 0 := by
  intro hz
  have e := weight_identity D C h s
  rw [hz,mul_zero] at e
  exact (pow_ne_zero 3 hd) e.symm

theorem term_cleared (D : Data) (C : Certified D) (h : K) (s : Fin 16)
    (a b c : Fin 16) (hd : eval h D.family.den ≠ 0) :
    eval h (D.q s) * term D h s a b c = primTerm D h s a b c := by
  unfold term
  rw [factor_identity D C h s 0 a hd, factor_identity D C h s 1 b hd,
    factor_identity D C h s 2 c hd]
  calc
    _ = ((eval h (D.divisor s 0) * eval h (D.divisor s 1) *
      eval h (D.divisor s 2) * eval h (D.q s)) / eval h D.family.den^3) *
      primTerm D h s a b c := by
        unfold primTerm
        field_simp [hd] <;> ring
    _ = _ := by rw [weight_identity D C h s, div_self (pow_ne_zero _ hd), one_mul]

theorem bad_nonzero (D : Data) (C : Certified D) (h : K)
    (hq : ∀ s, eval h (D.q s) ≠ 0) : eval h D.bad ≠ 0 := by
  intro hz
  have e := equal_sound h _ _ C.bad.1
  rw [eval_scale,hz,mul_zero] at e
  exact hq D.badTerm e

/-- Every normalized factor is primitive at every finite parameter,
including roots of the original common denominator. -/
theorem primitive_nonzero (D : Data) (C : Certified D) (h : K) (s : Fin 16) (m : Fin 3) :
    ∃ a : Fin 16, primCoord D h s m a ≠ 0 := by
  by_contra! hz
  let w := D.primitiveWitness s m
  have hcert := C.primitive s m
  change equalCheck (add (mul (D.primitive s m w.i) w.u)
    (mul (D.primitive s m w.j) w.v)) [w.constant] = true ∧ w.constant ≠ 0 at hcert
  have e := equal_sound h _ _ hcert.1
  rw [eval_add,eval_mul,eval_mul] at e
  change primCoord D h s m w.i * eval h w.u +
    primCoord D h s m w.j * eval h w.v = eval h [w.constant] at e
  rw [hz w.i,hz w.j,zero_mul,zero_mul,add_zero] at e
  have hcast : (w.constant : K) ≠ 0 := by exact_mod_cast hcert.2
  exact hcast (by simpa [eval] using e.symm)

def Collides (D : Data) (h : K) (s r : Fin 16) (m : Fin 3) : Prop :=
  ∀ a b : Fin 16, eval h (wedge D s r m a b) = 0

theorem finite_no_two_collision (D : Data) (C : Certified D) (h : K)
    (s r : Fin 16) (hs : s < r) (p : Fin 3) (hb : eval h D.bad ≠ 0) :
    ¬ (Collides D h s r (modePair p).1 ∧ Collides D h s r (modePair p).2) := by
  rintro ⟨h1,h2⟩
  let w := D.pairWitness s r p
  have hcert := C.pairs s r hs p
  change equalCheck (add (mul (wedge D s r (selectedMode p w.first) w.first.a w.first.b) w.u)
    (mul (wedge D s r (selectedMode p w.second) w.second.a w.second.b) w.v))
    (scale w.constant (powCoeffs D.bad w.power)) = true ∧ w.constant ≠ 0 at hcert
  have hz (z : WedgeChoice) : eval h (wedge D s r (selectedMode p z) z.a z.b) = 0 := by
    unfold selectedMode
    split_ifs
    · exact h2 z.a z.b
    · exact h1 z.a z.b
  have e := equal_sound h _ _ hcert.1
  rw [eval_add,eval_mul,eval_mul,hz w.first,hz w.second,zero_mul,zero_mul,add_zero,
    eval_scale,eval_powCoeffs] at e
  have hc : (w.constant : K) ≠ 0 := by exact_mod_cast hcert.2
  exact mul_ne_zero hc (pow_ne_zero _ hb) e.symm

def homCoord (D : Data) (u : K) (s : Fin 16) (m : Fin 3) (a : Fin 16) : K :=
  eval u (reverseHom (D.degree s m) (D.primitive s m a))

def homTerm (D : Data) (u : K) (s : Fin 16) (a b c : Fin 16) : K :=
  homCoord D u s 0 a * homCoord D u s 1 b * homCoord D u s 2 c

def qHom (D : Data) (u : K) (s : Fin 16) : K :=
  eval u (reverseHom (D.qDegree s) (D.q s))

theorem cast_eval_zero (p : Coeffs) : eval (0 : K) p = (eval (0 : ℤ) p : K) := by
  cases p <;> simp [eval]

theorem hom_zero_nonzero (D : Data) (C : Certified D) (s : Fin 16) (m : Fin 3) :
    homCoord D (0 : K) s m (D.leadWitness s m) ≠ 0 := by
  unfold homCoord
  rw [cast_eval_zero]
  have h : eval (0 : ℤ) (reverseHom (D.degree s m)
      (D.primitive s m (D.leadWitness s m))) ≠ 0 := C.leading s m
  intro hz
  exact h (Int.cast_injective (by simpa only [Int.cast_zero] using hz))

theorem qHom_zero_nonzero (D : Data) (C : Certified D) (s : Fin 16) :
    qHom D (0 : K) s ≠ 0 := by
  unfold qHom
  rw [cast_eval_zero]
  have h : eval (0 : ℤ) (reverseHom (D.qDegree s) (D.q s)) ≠ 0 :=
    (C.qDegrees s).2
  intro hz
  exact h (Int.cast_injective (by simpa only [Int.cast_zero] using hz))

theorem hom_coord_identity (D : Data) (C : Certified D) (h : K) (hh : h ≠ 0)
    (s : Fin 16) (m : Fin 3) (a : Fin 16) :
    homCoord D h⁻¹ s m a = (h⁻¹)^D.degree s m * primCoord D h s m a := by
  unfold homCoord primCoord
  rw [eval_reverseHom _ (inv_ne_zero hh) _ _ (C.degrees s m a), inv_inv]

theorem qHom_identity (D : Data) (C : Certified D) (h : K) (hh : h ≠ 0) (s : Fin 16) :
    qHom D h⁻¹ s = (h⁻¹)^D.qDegree s * eval h (D.q s) := by
  unfold qHom
  rw [eval_reverseHom _ (inv_ne_zero hh) _ _ (C.qDegrees s).1, inv_inv]

/-- This cleared identity covers finite and pole cases at infinity
without assuming a finite specialization of the tensor. -/
theorem reciprocal_term_identity (D : Data) (C : Certified D) (h : K) (hh : h ≠ 0)
    (hd : eval h D.family.den ≠ 0) (s : Fin 16) (a b c : Fin 16) :
    (h⁻¹)^totalDegree D s * (qHom D h⁻¹ s * term D h s a b c) =
      (h⁻¹)^D.qDegree s * homTerm D h⁻¹ s a b c := by
  unfold homTerm
  rw [qHom_identity D C h hh s, hom_coord_identity D C h hh s 0 a,
    hom_coord_identity D C h hh s 1 b, hom_coord_identity D C h hh s 2 c]
  have e := term_cleared D C h s a b c hd
  unfold primTerm at e
  rw [totalDegree, pow_add,pow_add]
  calc
    _ = (h⁻¹)^(D.qDegree s) * ((h⁻¹)^D.degree s 0 * (h⁻¹)^D.degree s 1 *
      (h⁻¹)^D.degree s 2) * (eval h (D.q s) * term D h s a b c) := by ring
    _ = _ := by rw [e]; ring

theorem infinity_finite_identity (D : Data) (C : Certified D) (hf : D.finiteInfinity = true)
    (h : K) (hh : h ≠ 0) (hd : eval h D.family.den ≠ 0) (s : Fin 16) (a b c : Fin 16) :
    qHom D h⁻¹ s * term D h s a b c = homTerm D h⁻¹ s a b c := by
  have e := reciprocal_term_identity D C h hh hd s a b c
  rw [C.finiteDegree hf s] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hh)) e

theorem infinity_pole_identity (D : Data) (C : Certified D) (hf : D.finiteInfinity = false)
    (h : K) (hh : h ≠ 0) (hd : eval h D.family.den ≠ 0) (a b c : Fin 16) :
    (h⁻¹)^(totalDegree D D.infinityPole-D.qDegree D.infinityPole) *
      (qHom D h⁻¹ D.infinityPole * term D h D.infinityPole a b c) =
      homTerm D h⁻¹ D.infinityPole a b c := by
  let s := D.infinityPole
  have hle := (C.infinitePole hf).le
  have e := reciprocal_term_identity D C h hh hd s a b c
  apply mul_left_cancel₀ (pow_ne_zero (D.qDegree s) (inv_ne_zero hh))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  exact e

def InfinityCollides (D : Data) (s r : Fin 16) (m : Fin 3) : Prop :=
  ∀ a b : Fin 16, homCoord D (0 : K) s m a * homCoord D 0 r m b -
    homCoord D 0 s m b * homCoord D 0 r m a = 0

theorem infinity_no_two_collision (D : Data) (C : Certified D) (hf : D.finiteInfinity = true)
    (s r : Fin 16) (hs : s < r) (p : Fin 3) :
    ¬ (InfinityCollides (K := K) D s r (modePair p).1 ∧
       InfinityCollides (K := K) D s r (modePair p).2) := by
  rintro ⟨h1,h2⟩
  let w := D.infinityWitness s r p
  have hcert := C.infinityPairs hf s r hs p
  have hz : homCoord D (0 : K) s (selectedMode p w) w.a *
      homCoord D 0 r (selectedMode p w) w.b -
      homCoord D 0 s (selectedMode p w) w.b *
      homCoord D 0 r (selectedMode p w) w.a = 0 := by
    unfold selectedMode
    split_ifs
    · exact h2 w.a w.b
    · exact h1 w.a w.b
  unfold homCoord at hz
  simp only [cast_eval_zero] at hz
  have hh : (leadWedge D s r (selectedMode p w) w.a w.b : K) = 0 := by
    simpa only [leadWedge, lead, Int.cast_sub, Int.cast_mul] using hz
  exact hcert (Int.cast_injective (by simpa only [Int.cast_zero] using hh))

end
end Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart
