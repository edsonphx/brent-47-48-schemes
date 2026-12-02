import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! Transport of regular polynomial evaluations with fraction-field
coefficients. Individual coefficients need not belong to the regular
ring: clear their common denominator, transport the exact equality, and
cancel the image of that fixed nonzero denominator. -/
namespace Brent.Paper2.Nonlinear.RegularPolynomialTransport
noncomputable section
variable {A F R K S : Type*} [CommRing A] [IsDomain A] [Field F]
  [Algebra A F] [IsFractionRing A F] [CommRing R] [CommRing K] [CommRing S]
variable (i : A →+* R) (e : R →+* K) (f : R →+* S)
  (j : F →+* K) (g : F →+* S)
variable (hi : ∀ d : A, e (i d)=j (algebraMap A F d))
  (hf : ∀ d : A, f (i d)=g (algebraMap A F d))
include i hi hf

private theorem cleared_lift (x : R) (p : Polynomial F) :
    ∃ d : nonZeroDivisors A, ∃ n : R,
      e n=j (algebraMap A F (d : A))*p.eval₂ j (e x) ∧
      f n=g (algebraMap A F (d : A))*p.eval₂ g (f x) := by
  induction p using Polynomial.induction_on with
  | C z =>
      obtain ⟨⟨n,d⟩,hd⟩ := IsLocalization.surj (nonZeroDivisors A) z
      refine ⟨d,i n,?_,?_⟩
      · rw [hi,Polynomial.eval₂_C]
        simpa only [map_mul,mul_comm] using congrArg j hd.symm
      · rw [hf,Polynomial.eval₂_C]
        simpa only [map_mul,mul_comm] using congrArg g hd.symm
  | add p q hp hq =>
      obtain ⟨d,n,hne,hnf⟩ := hp
      obtain ⟨d',n',hn'e,hn'f⟩ := hq
      refine ⟨d*d',n*i d'+n'*i d,?_,?_⟩
      · simp only [map_add,map_mul,hi,hne,hn'e,Polynomial.eval₂_add,
          Submonoid.coe_mul]
        ring
      · simp only [map_add,map_mul,hf,hnf,hn'f,Polynomial.eval₂_add,
          Submonoid.coe_mul]
        ring
  | monomial k a hp =>
      obtain ⟨d,n,hne,hnf⟩ := hp
      refine ⟨d,n*x,?_,?_⟩
      · rw [pow_succ,← mul_assoc,Polynomial.eval₂_mul_X]
        simp only [map_mul,hne]
        ring
      · rw [pow_succ,← mul_assoc,Polynomial.eval₂_mul_X]
        simp only [map_mul,hnf]
        ring

/-- An exact equality in an injective ambient ring determines the
transported polynomial evaluation. Neither the target nor the regular
ring is required to be a field or a domain. -/
theorem polynomial_evaluation (he : Function.Injective e)
    (a x : R) (p : Polynomial F) (ha : e a=p.eval₂ j (e x)) :
    f a=p.eval₂ g (f x) := by
  obtain ⟨d,n,hne,hnf⟩ := cleared_lift i e f j g hi hf x p
  have h : a*i d=n := by
    apply he
    rw [map_mul,hi,ha,hne]
    ring
  have hj := congrArg f h
  rw [map_mul,hf,hnf] at hj
  have hd : IsUnit (g (algebraMap A F (d : A))) :=
    (IsLocalization.map_units F d).map g
  apply hd.mul_right_cancel
  calc
    f a*g (algebraMap A F (d : A))=
        g (algebraMap A F (d : A))*p.eval₂ g (f x) := hj
    _ = p.eval₂ g (f x)*g (algebraMap A F (d : A)) := mul_comm _ _

end
end Brent.Paper2.Nonlinear.RegularPolynomialTransport
