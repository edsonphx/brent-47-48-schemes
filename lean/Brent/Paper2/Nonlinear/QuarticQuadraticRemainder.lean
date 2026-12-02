import Brent.Paper2.Nonlinear.QuarticCoefficientSampling

/-! Division-free coordinates of a quartic remainder by a scaled quadratic. -/
namespace Brent.Paper2.Nonlinear.QuarticQuadraticRemainder
variable {R : Type*} [CommRing R]

def constantCoordinate (A g d : R) (c : Fin 5 → R) : R :=
  d^3*c 0+A*d^3*c 2-A*g*d^2*c 3+A*(g^2*d+A*d^3)*c 4

def linearCoordinate (A g d : R) (c : Fin 5 → R) : R :=
  d^3*c 1-g*d^2*c 2+(g^2*d+A*d^3)*c 3-(g^3+2*A*g*d^2)*c 4

theorem constant_mul (A g d a : R) (c : Fin 5 → R) :
    constantCoordinate A g d (fun i => a*c i) =
      a*constantCoordinate A g d c := by
  simp only [constantCoordinate]
  ring

theorem linear_mul (A g d a : R) (c : Fin 5 → R) :
    linearCoordinate A g d (fun i => a*c i) =
      a*linearCoordinate A g d c := by
  simp only [linearCoordinate]
  ring

theorem division_identity (A g d t : R) (c : Fin 5 → R) :
    d^3*QuarticCoefficientSampling.evaluation c t =
      (d*t^2+g*t-A*d)*
        (d^2*c 4*t^2+(d^2*c 3-d*g*c 4)*t+
          d^2*c 2-d*g*c 3+(g^2+A*d^2)*c 4)+
      constantCoordinate A g d c+linearCoordinate A g d c*t := by
  simp only [QuarticCoefficientSampling.evaluation,constantCoordinate,linearCoordinate]
  ring

end Brent.Paper2.Nonlinear.QuarticQuadraticRemainder
