import Mathlib.Algebra.Field.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An exact coefficient certificate for a squared monic quadratic.

The fourth finite difference recovers its scalar factor using only the
five fixed values at 0, 1, 2, 3 and 4. This gives descent through a field
embedding without dividing by a source parameter or choosing a root.
The evaluations are an algebraic identity, not a numerical vanishing test.
-/
namespace Brent.Paper2.Nonlinear.QuarticFactorDescent

section Ring
variable {R : Type*} [CommRing R]

def fourthDifference (P : R → R) : R :=
  P 0-4*P 1+6*P 2-4*P 3+P 4

/-- The constant fourth difference of the squared monic quadratic.
The identity holds in every commutative ring. -/
theorem fourthDifference_square (A c v : R) :
    fourthDifference (fun x => (x*x+c*x-A)^2*v)=24*v := by
  unfold fourthDifference
  ring

/-- A denominator-free certificate, also valid over rings with
nilpotents such as the full first-jet coefficient ring. -/
theorem factor_certificate (P : R → R) (A c : R)
    (h : ∃ v : R, ∀ x, P x=(x*x+c*x-A)^2*v) :
    ∀ x, 24*P x=(x*x+c*x-A)^2*fourthDifference P := by
  obtain ⟨v,hv⟩ := h
  have hp : P=(fun x => (x*x+c*x-A)^2*v) := funext hv
  intro x
  rw [hp,fourthDifference_square]
  ring

end Ring

section Field
variable {F G : Type*} [Field F] [CharZero F] [Field G] [CharZero G]

def factor (P : F → F) : F := fourthDifference P/24

/-- Recover the exact factor even when the quadratic vanishes at zero. -/
theorem factor_eq (P : F → F) (A c v : F)
    (h : ∀ x, P x=(x*x+c*x-A)^2*v) : factor P=v := by
  have hp : P=(fun x => (x*x+c*x-A)^2*v) := funext h
  unfold factor
  rw [hp,fourthDifference_square]
  apply (div_eq_iff (by norm_num : (24 : F)≠0)).2
  exact mul_comm _ _

omit [CharZero F] [CharZero G] in
/-- The factor is assembled entirely in the source field. -/
theorem factor_map (f : F →+* G) (P : F → F) (Q : G → G)
    (h : ∀ x, f (P x)=Q (f x)) : f (factor P)=factor Q := by
  unfold factor fourthDifference
  simp only [map_div₀,map_sub,map_add,map_mul,map_ofNat]
  simp only [h,map_zero,map_one,map_ofNat]

omit [CharZero F] in
/-- Descent of a squared-quadratic factor needs no nonzero source
coordinate. The only inverse is the fixed characteristic-zero scalar 24. -/
theorem factor_descend (f : F →+* G) (P : F → F) (Q : G → G)
    (A c : F) (hn : ∀ x, f (P x)=Q (f x))
    (h : ∃ v : G, ∀ x, Q x=(x*x+f c*x-f A)^2*v) :
    ∀ x, P x=(x*x+c*x-A)^2*factor P := by
  obtain ⟨v,hv⟩ := h
  have hfactor : f (factor P)=v :=
    (factor_map f P Q hn).trans (factor_eq Q (f A) (f c) v hv)
  intro x
  apply f.injective
  rw [hn,hv,map_mul,map_pow,map_sub,map_add,map_mul,map_mul,hfactor]

end Field
end Brent.Paper2.Nonlinear.QuarticFactorDescent
