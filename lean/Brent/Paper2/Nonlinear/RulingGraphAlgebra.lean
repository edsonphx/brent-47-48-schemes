import Mathlib.Tactic.Ring

/-! Polynomial identities for the two graph ruling coordinates.
The entries of the two-by-two graph matrix remain independent
scalars; no source unit or marked value is used. -/
namespace Brent.Paper2.Nonlinear.RulingGraphAlgebra
variable {R : Type*} [CommRing R]

theorem reflection_product (h d z : R) :
    (4*d*(z+1)^2-h^2*z^2)*(4*d*(z+1)^2-h^2*(z+2)^2)+
      16*d*h^2*(z+1)^2 =
        (4*d*(z+1)^2-h^2*z*(z+2))^2 := by
  ring

theorem ratio_numerator (u v d z : R) :
    let h := u+v
    let f := 4*d*(z+1)^2-h^2*z*(z+2)
    let a := f-2*d*(z+1)*(z+2)
    let b := h*z*(z+2)
    2*(-(a*u+b*d))*(z+1)+z*h*(a+b*v) =
      -z*(u*(4*d*(z+1)^2-h^2*(z+2)^2)+4*d*h*(z+1)) := by
  dsimp only
  ring

theorem ratio_denominator (h d z : R) :
    let f := 4*d*(z+1)^2-h^2*z*(z+2)
    (z+1)*(f-4*d*(z+1)*(z+2))+z^2*h^2*(z+2)+f*(z+1) =
      z*(4*d*(z+1)^2-h^2*(z+2)^2) := by
  dsimp only
  ring

/-- Both graph coordinates have exactly the same polynomial factor,
including at singular parameter values. -/
theorem direction_factorization (A u v x z : R) :
    let h := u+v
    let d := u*v-A*x^2
    let f := 4*d*(z+1)^2-h^2*z*(z+2)
    let cminus := 4*d*(z+1)^2-h^2*z^2
    let cplus := 4*d*(z+1)^2-h^2*(z+2)^2
    let coupling := 4*d*h*(z+1)
    let n := -z*(u*cplus+coupling)
    let den := A*x*z*cplus
    let bzero := A*x*cminus
    let bone := coupling-u*cminus
    (-x)*(den*bzero+A*n*bone) =
        z*f^2*(-A*x*(u^2+A*x^2)) ∧
      (-x)*(den*bone+n*bzero)-(v-u)*n*bone =
        z*f^2*(u*(u^2-u*v+2*A*x^2)) := by
  dsimp only
  constructor <;> ring

end Brent.Paper2.Nonlinear.RulingGraphAlgebra
