import Mathlib.Tactic.Ring

/-! Exact scalar coefficient arithmetic after symmetric division.

The two coefficients of the root remainder have degree at most three
in the root product.  Their two highest coefficients share one scalar,
and their quadratic coefficients satisfy a second exact dependence. -/
namespace Brent.Paper2.Nonlinear.RulingTangentRemainder

variable {R : Type*} [CommRing R]

def quarticZero (k : Fin 5 → R) (s t : R) : R :=
  k 0-t*k 2-s*t*k 3+(t^2-s^2*t)*k 4

def quarticOne (k : Fin 5 → R) (s t : R) : R :=
  k 1+s*k 2+(s^2-t)*k 3+(s^3-2*s*t)*k 4

def residualZero (a b : Fin 4 → R) (k : Fin 5 → R)
    (v w p s t : R) : R :=
  let σ := s-p*t
  let q₀ := quarticZero k σ t
  let q₁ := quarticOne k σ t
  (a 0-t*a 2-σ*t*a 3)+t*(b 0-t*b 2-σ*t*b 3)-
    ((1+p*s)*v*q₀+t*(w-p*v)*(p*q₀-q₁))

def residualOne (a b : Fin 4 → R) (k : Fin 5 → R)
    (v w p s t : R) : R :=
  let σ := s-p*t
  let q₀ := quarticZero k σ t
  let q₁ := quarticOne k σ t
  (a 1+σ*a 2+(σ^2-t)*a 3)+t*(b 1+σ*b 2+(σ^2-t)*b 3)-
    ((1+p*s)*v*q₁+(w-p*v)*(q₀+s*q₁))

def top (b : Fin 4 → R) (k : Fin 5 → R) (w p s : R) : R :=
  b 3+(1+p*s)*k 4*w

def zeroConstant (a : Fin 4 → R) (k : Fin 5 → R) (v p s : R) : R :=
  a 0-(1+p*s)*v*k 0

def zeroLinear (a b : Fin 4 → R) (k : Fin 5 → R) (v w p s : R) : R :=
  b 0-a 2-s*a 3-(1+p*s)*v*(-k 2-s*k 3-s^2*k 4)-
    (w-p*v)*(p*k 0-(k 1+s*k 2+s^2*k 3+s^3*k 4))

def zeroQuadratic (a b : Fin 4 → R) (k : Fin 5 → R) (v w p s : R) : R :=
  -b 2-s*b 3+p*a 3-(1+p*s)*(k 4*v+(k 3+2*s*k 4)*w)

def oneConstant (a : Fin 4 → R) (k : Fin 5 → R) (v w p s : R) : R :=
  let d := k 1+s*k 2+s^2*k 3+s^3*k 4
  a 1+s*a 2+s^2*a 3-(1+p*s)*v*d-(w-p*v)*(k 0+s*d)

def oneLinear (a b : Fin 4 → R) (k : Fin 5 → R) (v w p s : R) : R :=
  let d := -p*k 2-(2*s*p+1)*k 3-(3*s^2*p+2*s)*k 4
  b 1+s*b 2+s^2*b 3-p*a 2-(2*s*p+1)*a 3-
    (1+p*s)*v*d-(w-p*v)*(-k 2-s*k 3-s^2*k 4+s*d)

/-- The fourth-degree term cancels before any source evaluation. -/
theorem zero_expansion (a b : Fin 4 → R) (k : Fin 5 → R) (v w p s t : R) :
    residualZero a b k v w p s t =
    zeroConstant a k v p s+t*zeroLinear a b k v w p s+
      t^2*zeroQuadratic a b k v w p s+t^3*p*top b k w p s := by
  simp only [residualZero, quarticZero, quarticOne, zeroConstant,
    zeroLinear, zeroQuadratic, top]
  ring

/-- The companion quadratic coefficient is `p` times the first one
minus `(1+p*s)` times the shared highest coefficient. -/
theorem one_expansion (a b : Fin 4 → R) (k : Fin 5 → R) (v w p s t : R) :
    residualOne a b k v w p s t =
    oneConstant a k v w p s+t*oneLinear a b k v w p s+
      t^2*(p*zeroQuadratic a b k v w p s-(1+p*s)*top b k w p s)+
      t^3*p^2*top b k w p s := by
  simp only [residualOne, quarticZero, quarticOne, oneConstant,
    oneLinear, zeroQuadratic, top]
  ring

end Brent.Paper2.Nonlinear.RulingTangentRemainder
