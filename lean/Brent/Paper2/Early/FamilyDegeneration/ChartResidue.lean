import Brent.Paper2.Early.FamilyDegeneration.Residue

/-! Specialization of actual primitive chart terms. The only hypothesis
on the chart tensor is entrywise integrality; no integrality assumption
is made on the original rational factor coordinates. -/
namespace Brent.Paper2.Early.FamilyDegeneration.ChartResidue
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart
open Brent.Paper2.Early.FamilyDegeneration.Residue

variable {K : Type*} [Field K] [CharZero K] (R : ValuationSubring K)
variable [CharZero (k R)]

def IntegralTerms (D : Data) (h : K) : Prop :=
  ∀ s a b c, Regular R (term D h s a b c)

def WedgeZero {F : Type*} [Field F] (x y : Fin 16 → F) : Prop :=
  ∀ a b, x a*y b-x b*y a=0

structure Limit (D : Data) (h : K) where
  v : Fin 16 → Fin 3 → Fin 16 → K
  v0 : Fin 16 → Fin 3 → Fin 16 → k R
  scalar : Fin 16 → Fin 3 → K
  atV : ∀ s m a, At R (v s m a) (v0 s m a)
  primitive : ∀ s m, ∃ a, v0 s m a ≠ 0
  factorization : ∀ s m a, coord D h s m a = scalar s m * v s m a
  productUnit : ∀ s, ∃ z : k R, z ≠ 0 ∧
    At R (scalar s 0 * scalar s 1 * scalar s 2) z
  noTwo : ∀ s r, s < r → ∀ p : Fin 3,
    ¬ (WedgeZero (v0 s (modePair p).1) (v0 r (modePair p).1) ∧
       WedgeZero (v0 s (modePair p).2) (v0 r (modePair p).2))
  formula : (∃ h0 : k R, At R h h0 ∧ v0 = primCoord D h0) ∨
    (D.finiteInfinity = true ∧ v0 = homCoord D (0 : k R))

theorem finite_q_unit (D : Data) (C : Certified D) (h : K) (h0 : k R)
    (hh : At R h h0) (hd : eval h D.family.den ≠ 0)
    (hI : IntegralTerms R D h) (s : Fin 16) : eval h0 (D.q s) ≠ 0 := by
  intro hz
  obtain ⟨a,ha⟩ := primitive_nonzero D C h0 s 0
  obtain ⟨b,hb⟩ := primitive_nonzero D C h0 s 1
  obtain ⟨c,hc⟩ := primitive_nonzero D C h0 s 2
  obtain ⟨z,hz0⟩ := hI s a b c
  have hq := at_eval R hh (D.q s)
  rw [hz] at hq
  have hleft := at_mul R hq hz0
  rw [term_cleared D C h s a b c hd,zero_mul] at hleft
  have hright : At R (primTerm D h s a b c) (primTerm D h0 s a b c) :=
    at_mul R (at_mul R (at_eval R hh _) (at_eval R hh _)) (at_eval R hh _)
  have he := at_unique R hright hleft
  exact mul_ne_zero (mul_ne_zero ha hb) hc he

theorem scalar_product (D : Data) (C : Certified D) (h : K) (s : Fin 16)
    (hd : eval h D.family.den ≠ 0) :
    (eval h (D.divisor s 0)/eval h D.family.den) *
      (eval h (D.divisor s 1)/eval h D.family.den) *
      (eval h (D.divisor s 2)/eval h D.family.den) = (eval h (D.q s))⁻¹ := by
  have hq := q_nonzero D C h s hd
  have e := weight_identity D C h s
  field_simp [hd,hq]
  linear_combination e

noncomputable def finiteLimit (D : Data) (C : Certified D) (h : K) (h0 : k R)
    (hh : At R h h0) (hd : eval h D.family.den ≠ 0)
    (hI : IntegralTerms R D h) : Limit R D h where
  v := primCoord D h
  v0 := primCoord D h0
  scalar s m := eval h (D.divisor s m)/eval h D.family.den
  atV s m a := at_eval R hh _
  primitive s m := primitive_nonzero D C h0 s m
  factorization s m a := factor_identity D C h s m a hd
  productUnit s := by
    have hq := finite_q_unit R D C h h0 hh hd hI s
    refine ⟨(eval h0 (D.q s))⁻¹,inv_ne_zero hq,?_⟩
    rw [scalar_product D C h s hd]
    exact at_inv R (at_eval R hh _) hq
  noTwo s r hsr p := by
    have hbad := bad_nonzero D C h0 (finite_q_unit R D C h h0 hh hd hI)
    intro h
    apply finite_no_two_collision D C h0 s r hsr p hbad
    constructor
    · intro a b
      simpa [wedge,eval_sub,eval_mul,primCoord] using h.1 a b
    · intro a b
      simpa [wedge,eval_sub,eval_mul,primCoord] using h.2 a b
  formula := Or.inl ⟨h0,hh,rfl⟩

theorem infinity_excluded (D : Data) (C : Certified D) (h : K)
    (hh : h ≠ 0) (hu : At R h⁻¹ 0) (hd : eval h D.family.den ≠ 0)
    (hI : IntegralTerms R D h) (hf : D.finiteInfinity = false) : False := by
  let s := D.infinityPole
  let a := D.leadWitness s 0
  let b := D.leadWitness s 1
  let c := D.leadWitness s 2
  have ha := hom_zero_nonzero (K := k R) D C s 0
  have hb := hom_zero_nonzero (K := k R) D C s 1
  have hc := hom_zero_nonzero (K := k R) D C s 2
  obtain ⟨z,hz⟩ := hI s a b c
  have hq : At R (qHom D h⁻¹ s) (qHom D (0 : k R) s) := at_eval R hu _
  have hpow := at_pow R hu (totalDegree D s-D.qDegree s)
  have hn : totalDegree D s-D.qDegree s ≠ 0 := by
    have e := C.infinitePole hf
    exact Nat.sub_ne_zero_of_lt e
  rw [zero_pow hn] at hpow
  have hleft := at_mul R hpow (at_mul R hq hz)
  rw [infinity_pole_identity D C hf h hh hd a b c,zero_mul] at hleft
  have hright : At R (homTerm D h⁻¹ s a b c) (homTerm D (0 : k R) s a b c) :=
    at_mul R (at_mul R (at_eval R hu _) (at_eval R hu _)) (at_eval R hu _)
  exact mul_ne_zero (mul_ne_zero ha hb) hc (at_unique R hright hleft)

theorem infinity_scalar_product (D : Data) (C : Certified D) (hf : D.finiteInfinity = true)
    (h : K) (hh : h ≠ 0) (hd : eval h D.family.den ≠ 0) (s : Fin 16) :
    ((eval h (D.divisor s 0)/eval h D.family.den) * h^D.degree s 0) *
    ((eval h (D.divisor s 1)/eval h D.family.den) * h^D.degree s 1) *
    ((eval h (D.divisor s 2)/eval h D.family.den) * h^D.degree s 2) =
      (qHom D h⁻¹ s)⁻¹ := by
  rw [qHom_identity D C h hh s, mul_inv_rev₀, inv_pow,inv_inv]
  calc
    _ = ((eval h (D.divisor s 0)/eval h D.family.den) *
      (eval h (D.divisor s 1)/eval h D.family.den) *
      (eval h (D.divisor s 2)/eval h D.family.den)) * h^totalDegree D s := by
        rw [totalDegree,pow_add,pow_add]
        ring
    _ = _ := by rw [scalar_product D C h s hd,C.finiteDegree hf s]

noncomputable def infinityLimit (D : Data) (C : Certified D) (h : K)
    (hh : h ≠ 0) (hu : At R h⁻¹ 0) (hd : eval h D.family.den ≠ 0)
    (hf : D.finiteInfinity = true) : Limit R D h where
  v := homCoord D h⁻¹
  v0 := homCoord D (0 : k R)
  scalar s m := (eval h (D.divisor s m)/eval h D.family.den)*h^D.degree s m
  atV s m a := at_eval R hu _
  primitive s m := ⟨D.leadWitness s m,hom_zero_nonzero D C s m⟩
  factorization s m a := by
    rw [factor_identity D C h s m a hd,hom_coord_identity D C h hh s m a]
    have e : h^D.degree s m * (h⁻¹)^D.degree s m = 1 := by
      rw [← mul_pow,mul_inv_cancel₀ hh,one_pow]
    calc
      _ = (eval h (D.divisor s m)/eval h D.family.den) *
          (1 * primCoord D h s m a) := by ring
      _ = _ := by rw [← e]; ring
  productUnit s := by
    have hq := qHom_zero_nonzero (K := k R) D C s
    refine ⟨(qHom D (0 : k R) s)⁻¹,inv_ne_zero hq,?_⟩
    rw [infinity_scalar_product D C hf h hh hd s]
    exact at_inv R (at_eval R hu _) hq
  noTwo s r hsr p := by
    exact infinity_no_two_collision D C hf s r hsr p
  formula := Or.inr ⟨hf,rfl⟩

/-- All finite affine tensor arcs have primitive projective limits.
This proves the pole exclusions at the true canceled denominators and
at infinity, and includes the two finite reciprocal limits. -/
theorem limit_exists (D : Data) (C : Certified D) (h : K)
    (hd : eval h D.family.den ≠ 0) (hI : IntegralTerms R D h) :
    Nonempty (Limit R D h) := by
  by_cases hmem : h ∈ R
  · obtain ⟨h0,hh⟩ := regular_of_mem R hmem
    exact ⟨finiteLimit R D C h h0 hh hd hI⟩
  · have hh : h ≠ 0 := by
      intro e
      exact hmem (e ▸ R.zero_mem)
    have hu := at_inverse_zero R h hmem
    cases hf : D.finiteInfinity with
    | false => exact (infinity_excluded R D C h hh hu hd hI hf).elim
    | true => exact ⟨infinityLimit R D C h hh hu hd hf⟩

end Brent.Paper2.Early.FamilyDegeneration.ChartResidue
