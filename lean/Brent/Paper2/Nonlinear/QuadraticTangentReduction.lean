import Mathlib.Tactic.Module

/-! The two source relations left after companion-polar contraction.
The identity is linear in the coefficient module and valid over every
commutative ring. It uses the original bilinear ordered-root equation. -/
namespace Brent.Paper2.Nonlinear.QuadraticTangentReduction

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def value (f : Fin 2 → Fin 3 → V) (l m : R) : V :=
  f 0 0+l • f 0 1+l^2 • f 0 2+
    m • (f 1 0+l • f 1 1+l^2 • f 1 2)

def constantResidual (f : Fin 2 → Fin 3 → V) (v w : V) (p σ : R) : V :=
  v+σ • w+p • f 0 0-f 0 1-σ • f 0 2

def linearResidual (f : Fin 2 → Fin 3 → V) (v w : V) (p σ : R) : V :=
  p • v-w+p • f 1 0-f 1 1-σ • f 1 2

theorem cleared_factor (f : Fin 2 → Fin 3 → V) (v w : V) (p σ l m : R) :
    (1+p*m) • ((m-l) • (v+l • w)+value f l m)-
        (1+p*l) • value f m m=
      (m-l) • (constantResidual f v w p σ+
        m • linearResidual f v w p σ+
        (l+m+p*l*m-σ) • (w-f 0 2-m • f 1 2)) := by
  unfold value constantResidual linearResidual
  module

/-- No six-coefficient interpolation is needed once the companion
contraction and these two original source relations are available. -/
theorem cleared_zero (f : Fin 2 → Fin 3 → V) (v w : V) (p σ l m : R)
    (hroot : l+m+p*l*m=σ)
    (hconstant : constantResidual f v w p σ=0)
    (hlinear : linearResidual f v w p σ=0) :
    (1+p*m) • ((m-l) • (v+l • w)+value f l m)-
      (1+p*l) • value f m m=0 := by
  rw [cleared_factor,hroot,sub_self,hconstant,hlinear]
  simp

end Brent.Paper2.Nonlinear.QuadraticTangentReduction
