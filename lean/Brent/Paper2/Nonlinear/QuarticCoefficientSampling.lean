import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact coefficient extraction for a quartic by five fixed evaluations.
The factor 24 clears every denominator, so the identities hold over
an arbitrary commutative ring. -/
namespace Brent.Paper2.Nonlinear.QuarticCoefficientSampling
variable {R : Type*} [CommRing R]

def evaluation (c : Fin 5 → R) (t : R) : R :=
  c 0+c 1*t+c 2*t^2+c 3*t^3+c 4*t^4

def linearSample (f : R → R) : R :=
  8*(f 1-f (-1))-(f 2-f (-2))

def clearedCoefficients (f : R → R) : Fin 5 → R :=
  ![24*f 0,
    16*(f 1-f (-1))-2*(f 2-f (-2)),
    16*(f 1+f (-1))-(f 2+f (-2))-30*f 0,
    2*(f 2-f (-2))-4*(f 1-f (-1)),
    (f 2+f (-2))-4*(f 1+f (-1))+6*f 0]

theorem cleared_evaluation (c : Fin 5 → R) (i : Fin 5) :
    clearedCoefficients (evaluation c) i = 24*c i := by
  fin_cases i <;> simp [clearedCoefficients,evaluation] <;> ring

theorem linear_coefficient (c : Fin 5 → R) :
    12*c 1 = linearSample (evaluation c) := by
  simp only [evaluation,linearSample]
  ring

theorem linear_sample_add (f g : R → R) :
    linearSample (fun t => f t+g t) = linearSample f+linearSample g := by
  simp only [linearSample]
  ring

theorem linear_sample_sub (f g : R → R) :
    linearSample (fun t => f t-g t) = linearSample f-linearSample g := by
  simp only [linearSample]
  ring

theorem linear_sample_mul (a : R) (f : R → R) :
    linearSample (fun t => a*f t) = a*linearSample f := by
  simp only [linearSample]
  ring

theorem cleared_mul (a : R) (f : R → R) (i : Fin 5) :
    clearedCoefficients (fun t => a*f t) i =
      a*clearedCoefficients f i := by
  fin_cases i <;> simp [clearedCoefficients] <;> ring

theorem cleared_add (f g : R → R) (i : Fin 5) :
    clearedCoefficients (fun t => f t+g t) i =
      clearedCoefficients f i+clearedCoefficients g i := by
  fin_cases i <;> simp [clearedCoefficients] <;> ring

end Brent.Paper2.Nonlinear.QuarticCoefficientSampling
