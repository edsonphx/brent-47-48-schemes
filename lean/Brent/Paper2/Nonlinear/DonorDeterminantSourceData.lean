import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Source coefficients for the original shifted donor determinant.
The thirteen source monomials are kept separate from the graph scalars.
All entries are integer polynomials in the two physical moduli and the
pencil variable. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantSourceData
open scoped BigOperators
variable {R : Type*} [CommRing R]

def evaluation (c : Fin 13 → R) (s r : R) : R :=
  c 0*s^2+c 1*s*r+c 2*r^2+
    c 3*s^2*r+c 4*s*r^2+
    c 5*s^3*r+c 6*s^2*r^2+c 7*s*r^3+
    c 8*s^3*r^2+c 9*s^2*r^3+
    c 10*s^4*r^2+c 11*s^3*r^3+c 12*s^2*r^4

/-- The rows give the coefficients of the mixing square, its products
with the four pencil diagonals, and the six principal two-minors. -/
def coefficients (A T t : R) : Fin 11 → Fin 13 → R :=
  ![![1,
    2,
    1,
    0,
    0,
    2,
    4,
    2,
    0,
    0,
    1,
    2,
    1],
    ![2*t*(-1),
    2*(-t-T),
    2*T*(-1),
    2*(A-T+(T+1)*t)*(-1),
    2*(A-T+(T+1)*t)*(-1),
    2*(-t+A),
    2*(-T*t-t-T+A),
    2*T*(-t-1),
    2*(A-T+(T+1)*t)*(-1),
    2*(A-T+(T+1)*t)*(-1),
    2*A,
    2*(-T*t+A),
    2*T*t*(-1)],
    ![2*A*T*(-1),
    2*A*(-t-T),
    2*A*t*(-1),
    2*(A*(T+1)-(A-T)*t)*(-1),
    2*(A*(T+1)-(A-T)*t)*(-1),
    2*T*(t-A),
    2*(T*t-A*t-A*T-A),
    2*A*(-t-1),
    2*(A*(T+1)-(A-T)*t)*(-1),
    2*(A*(T+1)-(A-T)*t)*(-1),
    2*T*t,
    2*(T*t-A),
    2*A*(-1)],
    ![2*(A*(T+1)-(A-T)*t)*(-1),
    2*(A*T*t-T*t+2*A*t-2*A*T+A^2-A),
    2*(A-T+(T+1)*t)*A,
    2*(A+T^2)*(A+1)*(-1),
    2*(A+T^2)*(A+1)*(-1),
    2*(-T^2*t-2*T*t+A*t+T^2-2*A*T-A),
    2*(-2*T^2*t+2*A*T*t-2*T*t+2*A*t-A*T^2+T^2-4*A*T+A^2-A),
    2*(-T^2*t+2*A*T*t+A*t-A*T^2-2*A*T+A^2),
    2*(A+T^2)*(A+1)*(-1),
    2*(A+T^2)*(A+1)*(-1),
    2*(A-T+(T+1)*t)*T*(-1),
    2*T*(-2*T*t+A*t-t-A*T+T-2*A),
    2*(A*(T+1)-(A-T)*t)*T*(-1)],
    ![2*(A-T+(T+1)*t)*A*T*(-1),
    2*T*(-A*T*t+T*t-2*A*t+2*A*T-A^2+A),
    2*(A*(T+1)-(A-T)*t)*T,
    2*(A+T^2)*(A+1)*t*(-1),
    2*(A+T^2)*(A+1)*t*(-1),
    2*A*(-T^2*t-2*T*t+A*t+T^2-2*A*T-A),
    2*(-A*T^2*t+T^2*t-4*A*T*t+A^2*t-A*t+2*A*T^2-2*A^2*T+2*A*T-2*A^2),
    2*(T^2*t-2*A*T*t-A*t+A*T^2+2*A*T-A^2),
    2*(A+T^2)*(A+1)*t*(-1),
    2*(A+T^2)*(A+1)*t*(-1),
    2*(A*(T+1)-(A-T)*t)*A*(-1),
    2*A*(-2*T*t+A*t-t-A*T+T-2*A),
    2*(A-T+(T+1)*t)*A*(-1)],
    ![4*A*T*t,
    8*A*T*t,
    4*A*T*t,
    4*(A+T^2)*(A+1)*t,
    4*(A+T^2)*(A+1)*t,
    8*A*T*t,
    16*A*T*t,
    8*A*T*t,
    4*(A+T^2)*(A+1)*t,
    4*(A+T^2)*(A+1)*t,
    4*A*T*t,
    8*A*T*t,
    4*A*T*t],
    ![4*(A*(T+1)-(A-T)*t)*t,
    4*(-A*T*t^2-A*t^2+T^2*t-A^2*t+A*T^2+A*T),
    4*(A-T+(T+1)*t)*A*T*(-1),
    4*(T+1)*(T*t^2-A*t^2+2*A*T*t+2*A*t-A*T+A^2),
    4*(T+1)*(-A*T*t^2-A*t^2+A*T^2*t+T^2*t+2*A*T*t-A^2*t+A*t+A^2*T+A^2),
    4*(T^2*t^2+T*t^2-T^2*t+A^2*t-A^2*T-A^2),
    4*(2*T^2*t^2-2*A*T*t^2-A*T^3*t+A*T^2*t+A*T*t-A*t+A*T^3-A^2*T^2+A*T-A^2),
    4*T*(-A*T*t^2-A*t^2+T^2*t-A^2*t+A*T^2+A*T),
    4*(T+1)*(T^2*t^2+T*t^2+A*T^2*t-T^2*t+2*A*T*t+A^2*t+A*t-A*T^2-A*T),
    4*(T+1)*T*(T*t^2-A*t^2+2*A*T*t+2*A*t-A*T+A^2),
    4*(A-T+(T+1)*t)*A*T*(-1),
    4*T*(T^2*t^2+T*t^2-T^2*t+A^2*t-A^2*T-A^2),
    4*(A*(T+1)-(A-T)*t)*T^2*t],
    ![4*(A-T+(T+1)*t)*A*T*t,
    4*T*(-T*t^2+A*t^2+A*T^2*t-A*t-A*T^2+A^2*T),
    4*(A*(T+1)-(A-T)*t)*T^2*(-1),
    4*(A-T)*(T^2*t^2-A*T*t^2+A*T^2*t-T^2*t+2*A*T*t-A^2*t-A*t-A*T^2+A^2*T),
    4*(A-T)*T*(T*t^2+t^2-2*T*t+2*A*t-A*T-A),
    4*A*(T*t^2-A*t^2-A*T^2*t+A*t+A*T^2-A^2*T),
    4*(-T^3*t^2-T^2*t^2-A^2*T*t^2-A^2*t^2+T^3*t+A*T^2*t-A^2*T*t-A^3*t+2*A^2*T^2+2*A^2*T),
    4*T*(-T^2*t^2+A*T*t^2-A*T^2*t+A*t-A*T+A^2),
    4*(A-T)*A*(-T*t^2-t^2+2*T*t-2*A*t+A*T+A),
    4*(A-T)*(T*t^2-A*t^2-A*T^2*t-T^2*t+2*A*T*t-A^2*t+A*t-A*T+A^2),
    4*(A*(T+1)-(A-T)*t)*A^2*(-1),
    4*A*(T^2*t^2-A*T*t^2+A*T^2*t-A*t+A*T-A^2),
    4*(A-T+(T+1)*t)*A*T*t],
    ![4*(A*(T+1)-(A-T)*t)*A*T,
    4*A*(T*t^2-A*t^2-A*T^2*t+A*t+A*T^2-A^2*T),
    4*(A-T+(T+1)*t)*A^2*t*(-1),
    4*(A-T)*(-T*t^2+A*t^2+A*T^2*t+T^2*t-2*A*T*t+A^2*t-A*t+A*T-A^2),
    4*(A-T)*A*(T*t^2+t^2-2*T*t+2*A*t-A*T-A),
    4*T*(-T*t^2+A*t^2+A*T^2*t-A*t-A*T^2+A^2*T),
    4*(2*A*T^2*t^2+2*A*T*t^2-T^3*t-A*T^2*t+A^2*T*t+A^3*t-A*T^3-A*T^2-A^3*T-A^3),
    4*A*(T^2*t^2-A*T*t^2+A*T^2*t-A*t+A*T-A^2),
    4*(A-T)*T*(-T*t^2-t^2+2*T*t-2*A*t+A*T+A),
    4*(A-T)*(-T^2*t^2+A*T*t^2-A*T^2*t+T^2*t-2*A*T*t+A^2*t+A*t+A*T^2-A^2*T),
    4*(A-T+(T+1)*t)*T^2*t*(-1),
    4*T*(-T^2*t^2+A*T*t^2-A*T^2*t+A*t-A*T+A^2),
    4*(A*(T+1)-(A-T)*t)*A*T],
    ![4*(A-T+(T+1)*t)*A^2*T^2,
    4*A*T*(A*T*t^2+A*t^2-T^2*t+A^2*t-A*T^2-A*T),
    4*(A*(T+1)-(A-T)*t)*A*T*t*(-1),
    4*(T+1)*A*T*(T*t^2-A*t^2+2*A*T*t+2*A*t-A*T+A^2),
    4*(T+1)*A*(T^2*t^2+T*t^2+A*T^2*t-T^2*t+2*A*T*t+A^2*t+A*t-A*T^2-A*T),
    4*A*T*(-T^2*t^2-T*t^2+T^2*t-A^2*t+A^2*T+A^2),
    4*A*(-T^3*t^2+A*T^2*t^2-T*t^2+A*t^2-A*T^3*t+A*T^2*t+A*T*t-A*t-2*A*T^2+2*A^2*T),
    4*A*(A*T*t^2+A*t^2-T^2*t+A^2*t-A*T^2-A*T),
    4*(T+1)*A*(-A*T*t^2-A*t^2+A*T^2*t+T^2*t+2*A*T*t-A^2*t+A*t+A^2*T+A^2),
    4*(T+1)*A*(T*t^2-A*t^2+2*A*T*t+2*A*t-A*T+A^2),
    4*(A*(T+1)-(A-T)*t)*A*T*t*(-1),
    4*A*(-T^2*t^2-T*t^2+T^2*t-A^2*t+A^2*T+A^2),
    4*(A-T+(T+1)*t)*A^2],
    ![4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    8*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*(A+T^2)*(A+1),
    4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*(A+T^2)*(A+1),
    8*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    16*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    8*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*(A+T^2)*(A+1),
    4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*(A+T^2)*(A+1),
    4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    8*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T,
    4*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*A*T]]

theorem evaluation_sum {ι : Type*} (S : Finset ι)
    (c : ι → Fin 13 → R) (s r : R) :
    evaluation (fun j => ∑ i ∈ S, c i j) s r =
      ∑ i ∈ S, evaluation (c i) s r := by
  simp only [evaluation,Finset.sum_add_distrib,Finset.sum_mul]

theorem evaluation_mul (a : R) (c : Fin 13 → R) (s r : R) :
    evaluation (fun j => a*c j) s r = a*evaluation c s r := by
  simp only [evaluation]
  ring

theorem map_evaluation {S : Type*} [CommRing S] (f : R →+* S)
    (c : Fin 13 → R) (s r : R) :
    f (evaluation c s r) =
      evaluation (fun j => f (c j)) (f s) (f r) := by
  simp [evaluation]

theorem map_coefficients {S : Type*} [CommRing S] (f : R →+* S)
    (A T t : R) :
    (fun i j => f (coefficients A T t i j)) =
      coefficients (f A) (f T) (f t) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [coefficients]

end Brent.Paper2.Nonlinear.DonorDeterminantSourceData
