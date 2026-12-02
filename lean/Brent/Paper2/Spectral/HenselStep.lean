import Brent.Paper2.Spectral.SquareZeroTaylor
import Mathlib.RingTheory.Ideal.Operations

/-! One exact Hensel step across a square-zero ideal. Both existence
and uniqueness are proved using a unit derivative. Iteration through
a complete separated inverse limit is a separate obligation. -/
namespace Brent.Paper2.Spectral.HenselStep
open Polynomial
open SquareZeroTaylor

variable {R : Type*} [CommRing R]

def correction (p : Polynomial R) (x : R) (u : Rˣ) : R :=
  -(p.eval x)*(↑u⁻¹ : R)

theorem correction_square (p : Polynomial R) (x : R) (u : Rˣ)
    (h : p.eval x*p.eval x=0) :
    correction p x u*correction p x u=0 := by
  unfold correction
  calc
    _ = (p.eval x*p.eval x)*(↑u⁻¹ : R)*(↑u⁻¹ : R) := by ring
    _ = 0 := by simp [h]

theorem eval_corrected (p : Polynomial R) (x : R) (u : Rˣ)
    (hd : p.derivative.eval x = u)
    (h : p.eval x*p.eval x=0) :
    p.eval (x+correction p x u)=0 := by
  rw [eval_taylor p x _ (correction_square p x u h),hd]
  unfold correction
  calc
    _ = p.eval x-p.eval x*((u : R)*(↑u⁻¹ : R)) := by ring
    _ = 0 := by simp

theorem correction_mem (I : Ideal R) (p : Polynomial R) (x : R)
    (u : Rˣ) (hx : p.eval x ∈ I) : correction p x u ∈ I := by
  unfold correction
  rw [mul_comm]
  exact Ideal.mul_mem_left I _ (I.neg_mem hx)

/-- An approximate root modulo a square-zero ideal has exactly one
actual root in its congruence class if the derivative is a unit. -/
theorem existsUnique_lift (I : Ideal R)
    (hI : ∀ a b : R, a∈I → b∈I → a*b=0)
    (p : Polynomial R) (x : R) (u : Rˣ)
    (hx : p.eval x∈I) (hd : p.derivative.eval x=u) :
    ∃! y : R, p.eval y=0 ∧ y-x∈I := by
  have hc : correction p x u∈I := correction_mem I p x u hx
  have hsq := hI (p.eval x) (p.eval x) hx hx
  have hroot := eval_corrected p x u hd hsq
  refine ⟨x+correction p x u,⟨hroot,?_⟩,?_⟩
  · convert hc using 1 <;> ring
  · intro y hy
    have heq : x+(y-x)=y := by ring
    have ht := eval_taylor p x (y-x) (hI _ _ hy.2 hy.2)
    rw [heq,hy.1,hd] at ht
    have hc' := eval_taylor p x (correction p x u) (hI _ _ hc hc)
    rw [hroot,hd] at hc'
    have hm : (u : R)*(y-x)=(u : R)*correction p x u :=
      add_left_cancel (ht.symm.trans hc')
    have hh := congrArg (fun z : R => (↑u⁻¹ : R)*z) hm
    have he : y-x=correction p x u := by simpa [← mul_assoc] using hh
    calc
      y = x+(y-x) := by ring
      _ = x+correction p x u := by rw [he]

end Brent.Paper2.Spectral.HenselStep
