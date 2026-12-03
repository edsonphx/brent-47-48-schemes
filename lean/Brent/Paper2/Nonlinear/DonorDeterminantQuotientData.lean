import Brent.Paper2.Nonlinear.DonorDeterminantSourceData
import Brent.Paper2.Nonlinear.QuarticCoefficientSampling
import Brent.Paper2.Nonlinear.QuarticQuadraticRemainder

/-! Graph weights of the source-coordinate expansion of a shifted donor determinant. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantQuotientData
variable {R : Type*} [CommRing R]

def contraction (a b : Fin 11 → R) : R :=
  a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3+a 4*b 4+a 5*b 5+
    a 6*b 6+a 7*b 7+a 8*b 8+a 9*b 9+a 10*b 10

def weights (A T t : R) (w d : Fin 4 → R) : Fin 11 → R :=
  let P := A-T+(T+1)*t
  let Q := A*(T+1)-(A-T)*t
  ![16*A^2*T^2*t*P*Q*w 0*w 1*w 2*w 3+d 0*d 1*d 2*d 3,
    -w 0*d 1*(4*A*T*P*Q*w 2*w 3+d 2*d 3),
    -w 1*d 0*(4*A*T*P*Q*w 2*w 3+d 2*d 3),
    -w 2*d 3*(4*A*T*t*w 0*w 1+d 0*d 1),
    -w 3*d 2*(4*A*T*t*w 0*w 1+d 0*d 1),
    d 2*d 3*w 0*w 1,d 1*d 3*w 0*w 2,d 1*d 2*w 0*w 3,
    d 0*d 3*w 1*w 2,d 0*d 2*w 1*w 3,d 0*d 1*w 2*w 3]

def sourceCoefficients (A T t : R) (w d : Fin 4 → R) : Fin 13 → R :=
  fun j => contraction (weights A T t w d)
    (fun i => DonorDeterminantSourceData.coefficients A T t i j)

theorem evaluation_contraction (a : Fin 11 → R)
    (c : Fin 11 → Fin 13 → R) (s r : R) :
    contraction a (fun i => DonorDeterminantSourceData.evaluation (c i) s r) =
      DonorDeterminantSourceData.evaluation
        (fun j => contraction a (fun i => c i j)) s r := by
  simp only [contraction,DonorDeterminantSourceData.evaluation]
  ring

theorem map_contraction {S : Type*} [CommRing S] (f : R →+* S)
    (a b : Fin 11 → R) :
    f (contraction a b) = contraction (fun i => f (a i)) (fun i => f (b i)) := by
  simp [contraction]

theorem map_weights {S : Type*} [CommRing S] (f : R →+* S)
    (A T t : R) (w d : Fin 4 → R) :
    (fun i => f (weights A T t w d i)) =
      weights (f A) (f T) (f t) (fun i => f (w i)) (fun i => f (d i)) := by
  funext i
  fin_cases i <;> simp [weights] <;> norm_num

theorem map_sourceCoefficients {S : Type*} [CommRing S] (f : R →+* S)
    (A T t : R) (w d : Fin 4 → R) :
    (fun j => f (sourceCoefficients A T t w d j)) =
      sourceCoefficients (f A) (f T) (f t)
        (fun i => f (w i)) (fun i => f (d i)) := by
  funext j
  dsimp only [sourceCoefficients]
  rw [map_contraction,map_weights]
  apply congrArg (contraction (weights (f A) (f T) (f t)
    (fun i => f (w i)) (fun i => f (d i))))
  funext i
  exact congrFun (congrFun
    (DonorDeterminantSourceData.map_coefficients f A T t) i) j

theorem sampling_evaluation (c : R → Fin 13 → R) (s r : R) (i : Fin 5) :
    QuarticCoefficientSampling.clearedCoefficients
      (fun t => DonorDeterminantSourceData.evaluation (c t) s r) i =
      DonorDeterminantSourceData.evaluation
        (fun j => QuarticCoefficientSampling.clearedCoefficients (fun t => c t j) i) s r := by
  fin_cases i <;>
    simp [QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceData.evaluation] <;> ring

theorem constant_evaluation (A g d : R) (c : Fin 5 → Fin 13 → R) (s r : R) :
    QuarticQuadraticRemainder.constantCoordinate A g d
      (fun i => DonorDeterminantSourceData.evaluation (c i) s r) =
      DonorDeterminantSourceData.evaluation
        (fun j => QuarticQuadraticRemainder.constantCoordinate A g d (fun i => c i j)) s r := by
  simp only [QuarticQuadraticRemainder.constantCoordinate,DonorDeterminantSourceData.evaluation]
  ring

theorem linear_evaluation (A g d : R) (c : Fin 5 → Fin 13 → R) (s r : R) :
    QuarticQuadraticRemainder.linearCoordinate A g d
      (fun i => DonorDeterminantSourceData.evaluation (c i) s r) =
      DonorDeterminantSourceData.evaluation
        (fun j => QuarticQuadraticRemainder.linearCoordinate A g d (fun i => c i j)) s r := by
  simp only [QuarticQuadraticRemainder.linearCoordinate,DonorDeterminantSourceData.evaluation]
  ring

end Brent.Paper2.Nonlinear.DonorDeterminantQuotientData
