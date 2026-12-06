import Brent.Paper2.Nonlinear.HomogeneousGraphParity
import Brent.Paper2.Nonlinear.QuarticCoefficientSampling

/-! Directional coefficients of the quadratic and cubic graph invariants.
The coefficients are defined over an arbitrary commutative ring and retain
both homogeneous pencil coordinates. -/
namespace Brent.Paper2.Nonlinear.GraphPolynomialPolarization
open HomogeneousGraphParity QuarticCoefficientSampling
variable {K : Type*} [CommRing K]

def quadricPolar (A B t : K) (v g e : Fin 4 → K) : K :=
  A*t*(e 0*g 2+g 0*e 2)*v 1*v 3+
  B*((e 0*g 3+g 0*e 3)*v 1*v 2+
    (e 1*g 2+g 1*e 2)*v 0*v 3)-
  t*(e 1*g 3+g 1*e 3)*v 0*v 2

def cubicPolar (A B t u x y : K) (v g e : Fin 4 → K) : K :=
  let P := firstAxis B t x y
  let Q := secondAxis A B t x y
  let R := polar A B t x y
  let S := scale A B t
  A*u*(P*Q^2*e 0*v 1*v 2*v 3+P^2*Q*e 1*v 0*v 2*v 3+
    S*x*y^2*e 2*v 0*v 1*v 3+S*x^2*y*e 3*v 0*v 1*v 2)+
  2*S*(P*Q*(e 0*g 1+g 0*e 1)*v 2*v 3+
    x*y*(e 2*g 3+g 2*e 3)*v 0*v 1)+
  2*B*R*(A*t*(e 0*g 2+g 0*e 2)*v 1*v 3+
    B*(e 1*g 2+g 1*e 2)*v 0*v 3)+
  2*S*t*x*y*(A*(e 0*g 2+g 0*e 2)*v 1*v 3+
    (e 1*g 3+g 1*e 3)*v 0*v 2)+
  S*y*(e 0*g 1*g 2+g 0*e 1*g 2+g 0*g 1*e 2)*v 3+
  S*x*(e 0*g 1*g 3+g 0*e 1*g 3+g 0*g 1*e 3)*v 2+
  Q*(e 0*g 2*g 3+g 0*e 2*g 3+g 0*g 2*e 3)*v 1+
  P*(e 1*g 2*g 3+g 1*e 2*g 3+g 1*g 2*e 3)*v 0

/-- Exact extraction of the first diagonal coefficient; higher terms cancel
as a universal ring identity. -/
theorem quadric_extraction (A B t : K) (v g e : Fin 4 → K) :
    linearSample (fun a => quadric A B t v (fun i => g i+a*e i)) =
      12*quadricPolar A B t v g e := by
  dsimp [linearSample,quadric,quadricPolar]
  ring

theorem cubic_extraction (A B t u x y : K) (v g e : Fin 4 → K) :
    linearSample (fun a => cubic A B t u x y v (fun i => g i+a*e i)) =
      12*cubicPolar A B t u x y v g e := by
  dsimp [linearSample,cubic,cubicPolar]
  ring

end Brent.Paper2.Nonlinear.GraphPolynomialPolarization
