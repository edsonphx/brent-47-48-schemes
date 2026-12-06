import Brent.Paper2.Nonlinear.RulingTangentRemainder
import Mathlib.Tactic.LinearCombination

/-! Exact evaluation of the symmetric tangent remainder at its
original ordered roots. No root difference, leading coefficient, or
discriminant is inverted. -/
namespace Brent.Paper2.Nonlinear.TangentRemainderEvaluation

open RulingTangentRemainder
variable {R : Type*} [CommRing R]

def cubic (a : Fin 4 → R) (x : R) : R :=
  a 0+x*a 1+x^2*a 2+x^3*a 3

def quartic (k : Fin 5 → R) (x : R) : R :=
  k 0+x*k 1+x^2*k 2+x^3*k 3+x^4*k 4

theorem cubic_reduction (a : Fin 4 → R) (s t l : R)
    (h : l^2=s*l-t) :
    cubic a l=(a 0-t*a 2-s*t*a 3)+
      l*(a 1+s*a 2+(s^2-t)*a 3) := by
  unfold cubic
  linear_combination (a 2+(l+s)*a 3)*h

theorem quartic_reduction (k : Fin 5 → R) (s t l : R)
    (h : l^2=s*l-t) :
    quartic k l=quarticZero k s t+l*quarticOne k s t := by
  unfold quartic quarticZero quarticOne
  linear_combination (k 2+(l+s)*k 3+(l^2+s*l+s^2-t)*k 4)*h

theorem weighted_line (p s l m v w : R)
    (h : l+m=s-p*(l*m)) :
    (1+p*m)*(v+l*w)=(1+p*s)*v+(l+p*(l*m))*(w-p*v) := by
  linear_combination p*v*h

/-- The full scalar expression has precisely the two recorded root
remainder coordinates. This equality is valid at coincident roots as
well as separated roots, in every commutative ring. -/
theorem evaluate (a b : Fin 4 → R) (k : Fin 5 → R)
    (p s l m v w : R) (h : l+m=s-p*(l*m)) :
    cubic a l+(l*m)*cubic b l-
      quartic k l*((1+p*m)*(v+l*w))=
    residualZero a b k v w p s (l*m)+
      l*residualOne a b k v w p s (l*m) := by
  have hq : l^2=(s-p*(l*m))*l-l*m := by
    linear_combination l*h
  rw [cubic_reduction a _ _ _ hq,cubic_reduction b _ _ _ hq,
    quartic_reduction k _ _ _ hq,weighted_line p s l m v w h]
  unfold residualZero residualOne
  dsimp only
  linear_combination -(quarticOne k (s-p*(l*m)) (l*m)*(w-p*v))*hq

/-- Removing a multiple of the common highest coefficient avoids an
unnecessary third-degree adjugate contraction in the middle certificate. -/
def quadraticStar (a b : Fin 4 → R) (k : Fin 5 → R)
    (v w p s : R) : R :=
  -b 2+p*a 3-(1+p*s)*(k 4*v+(k 3+s*k 4)*w)

theorem quadraticStar_eq (a b : Fin 4 → R) (k : Fin 5 → R)
    (v w p s : R) :
    quadraticStar a b k v w p s=
      zeroQuadratic a b k v w p s+s*top b k w p s := by
  unfold quadraticStar zeroQuadratic top
  ring

def linearStar (a b : Fin 4 → R) (k : Fin 5 → R)
    (v w p s : R) : R :=
  let q := k 2+s*k 3+s^2*k 4
  let c := p*k 2+(2*s*p+1)*k 3+(3*s^2*p+2*s)*k 4
  b 1+s*b 2-p*a 2-(2*s*p+1)*a 3+q*(w-p*v)+
    c*(v+s*w)-s^2*(1+p*s)*k 4*w

theorem linearStar_eq (a b : Fin 4 → R) (k : Fin 5 → R)
    (v w p s : R) :
    linearStar a b k v w p s=
      oneLinear a b k v w p s-s^2*top b k w p s := by
  unfold linearStar oneLinear top
  ring

/-- Six exact source coefficient identities exhaust the scalar
remainder. Their statements retain the fixed source coefficient scale. -/
theorem evaluate_zero (a b : Fin 4 → R) (k : Fin 5 → R)
    (p s l m v w : R) (h : l+m=s-p*(l*m))
    (h₀ : zeroConstant a k v p s=0)
    (h₁ : zeroLinear a b k v w p s=0)
    (h₂ : quadraticStar a b k v w p s=0)
    (h₃ : oneConstant a k v w p s=0)
    (h₄ : linearStar a b k v w p s=0)
    (h₅ : top b k w p s=0) :
    cubic a l+(l*m)*cubic b l-
      quartic k l*((1+p*m)*(v+l*w))=0 := by
  have hz : zeroQuadratic a b k v w p s=0 := by
    simpa only [quadraticStar_eq,h₅,mul_zero,add_zero] using h₂
  have ho : oneLinear a b k v w p s=0 := by
    simpa only [linearStar_eq,h₅,mul_zero,sub_zero] using h₄
  rw [evaluate a b k p s l m v w h,zero_expansion,one_expansion,
    h₀,h₁,hz,h₃,ho,h₅]
  ring

end Brent.Paper2.Nonlinear.TangentRemainderEvaluation
