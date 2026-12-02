import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic

/-! Exact degree argument in C195-G and C195-I.
Two simple graph roots determine a quadratic residual; two double
roots determine a quartic residual. No interpolation in the six base
variables and no specialization-based inference of vanishing. -/
namespace Brent.Paper2.Nonlinear.RulingDegree
open Polynomial
variable {K : Type*} [Field K]

noncomputable def rootPair (a b : K) : K[X] := (X-C a)*(X-C b)

theorem factor_two (f : K[X]) (a b : K) (hab : a≠b)
    (ha : f.eval a=0) (hb : f.eval b=0) :
    rootPair a b ∣ f := by
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot f a from ha)
  have hgb : g.eval b=0 := by
    rw [hg,eval_mul,eval_sub,eval_X,eval_C] at hb
    exact (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hab.symm)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot g b from hgb)
  refine ⟨q,?_⟩
  rw [hg,hq,rootPair,mul_assoc]

theorem factor_double (f : K[X]) (a : K)
    (h0 : f.eval a=0) (h1 : f.derivative.eval a=0) :
    (X-C a)^2 ∣ f := by
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot f a from h0)
  have hga : g.eval a=0 := by
    rw [hg,derivative_mul] at h1
    simpa using h1
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot g a from hga)
  refine ⟨q,?_⟩
  rw [hg,hq,pow_two,mul_assoc]

theorem factor_two_double (f : K[X]) (a b : K) (hab : a≠b)
    (ha : f.eval a=0) (hb : f.eval b=0)
    (hda : f.derivative.eval a=0) (hdb : f.derivative.eval b=0) :
    (rootPair a b)^2 ∣ f := by
  obtain ⟨g,hg⟩ := factor_double f a ha hda
  have hunit : ((X-C a)^2 : K[X]).eval b≠0 := by
    simpa using pow_ne_zero 2 (sub_ne_zero.mpr hab.symm)
  have hgb : g.eval b=0 := by
    rw [hg,eval_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left hunit
  have hdgb : g.derivative.eval b=0 := by
    rw [hg,derivative_mul,eval_add,eval_mul,eval_mul,hgb,mul_zero,zero_add] at hdb
    exact (mul_eq_zero.mp hdb).resolve_left hunit
  obtain ⟨q,hq⟩ := factor_double g b hgb hdgb
  refine ⟨q,?_⟩
  rw [hg,hq,rootPair,mul_pow,mul_assoc]

theorem rootPair_degree (a b : K) : (rootPair a b).natDegree=2 := by
  rw [rootPair,natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)]
  simp

theorem rootPair_ne_zero (a b : K) : rootPair a b≠0 :=
  mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)

theorem constant_quotient {f Q : K[X]} {n : Nat}
    (hQ : Q≠0) (hdegQ : Q.natDegree=n)
    (hf : f.natDegree≤n) (hdiv : Q∣f) :
    ∃ c : K, f=Q*C c := by
  obtain ⟨q,hq⟩ := hdiv
  by_cases hz : q=0
  · exact ⟨0,by simp [hq,hz]⟩
  have hdeg : q.natDegree≤0 := by
    rw [hq,natDegree_mul hQ hz,hdegQ] at hf
    omega
  exact ⟨q.coeff 0, by rw [hq,← eq_C_of_natDegree_le_zero hdeg]⟩

theorem quadratic (f : K[X]) (a b : K) (hab : a≠b)
    (hf : f.natDegree≤2) (ha : f.eval a=0) (hb : f.eval b=0) :
    ∃ c : K, f=rootPair a b*C c :=
  constant_quotient (rootPair_ne_zero a b) (rootPair_degree a b) hf
    (factor_two f a b hab ha hb)

theorem quartic (f : K[X]) (a b : K) (hab : a≠b)
    (hf : f.natDegree≤4) (ha : f.eval a=0) (hb : f.eval b=0)
    (hda : f.derivative.eval a=0) (hdb : f.derivative.eval b=0) :
    ∃ c : K, f=(rootPair a b)^2*C c := by
  apply constant_quotient (pow_ne_zero 2 (rootPair_ne_zero a b)) _ hf
    (factor_two_double f a b hab ha hb hda hdb)
  rw [natDegree_pow,rootPair_degree]

theorem quadratic_double_zero (f : K[X]) (a b : K) (hab : a≠b)
    (hf : f.natDegree≤2) (ha : f.eval a=0) (hb : f.eval b=0)
    (hda : f.derivative.eval a=0) (hdb : f.derivative.eval b=0) :
    f=0 := by
  obtain ⟨q,hq⟩ := factor_two_double f a b hab ha hb hda hdb
  by_contra hn
  have hqn : q≠0 := by
    intro hz
    apply hn
    simp [hq,hz]
  rw [hq,natDegree_mul (pow_ne_zero 2 (rootPair_ne_zero a b)) hqn,
    natDegree_pow,rootPair_degree] at hf
  omega

/-- Q=x²+cg*x-A at its two graph roots. -/
theorem graph_quadratic (a b cg A : K) (hab : a≠b)
    (ha : a*a+cg*a-A=0) (hb : b*b+cg*b-A=0) :
    rootPair a b=X^2+C cg*X-C A := by
  have h : (a-b)*(a+b+cg)=0 := by
    linear_combination ha-hb
  have hs : a+b+cg=0 :=
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
  have hp : a*b= -A := by
    linear_combination a*hs-ha
  have hsum : a+b= -cg := by linear_combination hs
  unfold rootPair
  calc
    _ = X^2-C (a+b)*X+C (a*b) := by simp [map_add,map_mul]; ring
    _ = _ := by rw [hsum,hp,map_neg,map_neg]; ring

/-- The cubic-coefficient relation (I): after the normalization
used in C195-I, a common quadratic numerator gives the same
weighted coefficient on either root of Q+uP. -/
theorem cubic_relation (Q P f : K[X]) (k u l m : K)
    (hf : f=Q*C k)
    (hl : Q.eval l= -u*P.eval l) (hm : Q.eval m= -u*P.eval m)
    (hlp : P.eval l≠0) (hmp : P.eval m≠0) :
    f.eval l/P.eval l=f.eval m/P.eval m := by
  simp only [hf,eval_mul,eval_C,hl,hm]
  field_simp [hlp,hmp]

/-- The quadratic-coefficient relation (IV): double vanishing gives
a common Q² numerator, hence equality after dividing by P². -/
theorem quadratic_relation (Q P f : K[X]) (k u l m : K)
    (hf : f=Q^2*C k)
    (hl : Q.eval l= -u*P.eval l) (hm : Q.eval m= -u*P.eval m)
    (hlp : P.eval l≠0) (hmp : P.eval m≠0) :
    f.eval l/(P.eval l)^2=f.eval m/(P.eval m)^2 := by
  simp only [hf,eval_mul,eval_pow,eval_C,hl,hm]
  field_simp [hlp,hmp]
  <;> ring

end Brent.Paper2.Nonlinear.RulingDegree
