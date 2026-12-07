import Brent.Paper2.Nonlinear.AdjugateCoefficientTrace
import Brent.Paper2.Nonlinear.ReceivingCofactorFrame
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Polynomial source coordinates for the compact original cofactor
numerator. Only s and r become formal variables; all original graph
scalars remain coefficients, and evaluation recovers the original
physical matrices without a nonvanishing assumption. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourcePolynomial
open PhysicalSource SpectralCofactorSource
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false

abbrev Bivariate := Polynomial (Polynomial K)
abbrev MatrixPolynomial := Matrix (Fin 4) (Fin 4) (Bivariate (K := K))

def constant (a : K) : Bivariate (K := K) := Polynomial.C (Polynomial.C a)
def sVar : Bivariate (K := K) := Polynomial.X
def rVar : Bivariate (K := K) := Polynomial.C Polynomial.X

def embedding : K →+* Bivariate (K := K) := Polynomial.C.comp Polynomial.C

def constantMatrix (M : M4 (K := K)) : MatrixPolynomial (K := K) :=
  M.map (embedding (K := K))

def sourceBase (b : Base K) (s r : K) : Base K := { b with s := s, r := r }

def frame (b : Base K) (s r : Bivariate (K := K)) :
    EvenPencilFrame.Data (Bivariate (K := K)) where
  p := r*(s-1)
  q := r+1
  t := s*(r+1)
  v := s-1
  r := r
  s := s
  a := constant b.A*s+constant b.T
  b := constant b.A+constant b.T*s
  c := s*(constant b.T*r+1)
  d := constant b.A*(constant b.T+r)
  scale := constant ((b.A+1)*k b)

def alternating (b : Base K) (s r : Bivariate (K := K)) :
    MatrixPolynomial (K := K) :=
  SkewProduct.skew
    ![0,s*(r+1)*constant ((b.w+b.z)*G b),
      -r*(s-1)*constant (b.w*G b),
      r*(s-1)*constant (b.w+b.z),r*(r+1)*constant b.w,0]

def sourceTiny (b : Base K) (s r : Bivariate (K := K)) :
    MatrixPolynomial (K := K) :=
  SkewProduct.skew (EvenPencilFrame.rightEntries (frame b s r))

def sourceAdjugate (b : Base K) (s r : Bivariate (K := K)) :
    MatrixPolynomial (K := K) :=
  PfaffianAdjugate.adj (EvenPencilFrame.rightEntries (frame b s r))

def rightSource (b : Base K) (s r : Bivariate (K := K)) (x y : K) :
    MatrixPolynomial (K := K) :=
  constant (2*b.A*b.T) •
    (EvenPencilFrame.leftFrame (frame b s r) *
      constantMatrix (Matrix.diagonal (evenPencilDirections b x y)) *
        EvenPencilFrame.transfer (frame b s r))

def leftMatrix (b : Base K) (s r : Bivariate (K := K)) (x y : K) :
    MatrixPolynomial (K := K) :=
  constantMatrix (PhysicalPencilAlternatingTransfer.rowComplement b *
      PhysicalPencilAlternatingTransfer.spin b x y) * sourceTiny b s r -
    alternating b s r *
      constantMatrix (PhysicalPencilAlternatingTransfer.graphDiagonal b x y)

def rightMatrix (b : Base K) (s r : Bivariate (K := K)) (x y : K) :
    MatrixPolynomial (K := K) :=
  constantMatrix (ReceivingAdjugateFrame.rowGauge b) * rightSource b s r x y -
    constantMatrix (PhysicalPencilAlternatingTransfer.graphDiagonal b x y) *
      sourceAdjugate b s r

def numerator (b : Base K) (s r : Bivariate (K := K)) (i j : Fin 4) :
    Bivariate (K := K) :=
  Matrix.trace
    (adjCoeff (leftMatrix b s r 0 b.A) (leftMatrix b s r (-1) 0) i *
      (adjCoeff (rightMatrix b s r 0 b.A) (rightMatrix b s r (-1) 0) j).transpose)

def difference (b : Base K) (i j : Fin 4) : Bivariate (K := K) :=
  numerator b sVar rVar i j-numerator b (-sVar) (-rVar) i j

def coefficient (p : Bivariate (K := K)) (sDegree rDegree : Nat) : K :=
  (p.coeff sDegree).coeff rDegree

def evaluation (s r : K) : Bivariate (K := K) →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom r) s

@[simp] theorem evaluation_constant (s r a : K) :
    evaluation s r (constant a)=a := by
  simp [evaluation,constant]

@[simp] theorem evaluation_sVar (s r : K) :
    evaluation s r sVar=s := by
  simp [evaluation,sVar]

@[simp] theorem evaluation_rVar (s r : K) :
    evaluation s r rVar=r := by
  simp [evaluation,rVar]

private theorem evaluation_constantMatrix (s r : K) (M : M4 (K := K)) :
    (constantMatrix M).map (evaluation s r)=M := by
  ext i j
  change evaluation s r (constant (M i j))=M i j
  exact evaluation_constant s r (M i j)

private theorem evaluation_smul (s r : K) (a : Bivariate (K := K))
    (M : MatrixPolynomial (K := K)) :
    (a • M).map (evaluation s r)=evaluation s r a • M.map (evaluation s r) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

private theorem evaluation_leftFrame (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 : K) :
    (EvenPencilFrame.leftFrame (frame b s r)).map (evaluation s0 r0)=
      EvenPencilFrame.leftFrame
        (evenPencilFrame (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EvenPencilFrame.leftFrame,frame,evenPencilFrame,sourceBase,
      Matrix.map_apply,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_zero]

private theorem evaluation_transfer (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 : K) :
    (EvenPencilFrame.transfer (frame b s r)).map (evaluation s0 r0)=
      EvenPencilFrame.transfer
        (evenPencilFrame (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EvenPencilFrame.transfer,frame,evenPencilFrame,sourceBase,
      Matrix.map_apply,map_mul,map_ofNat,map_one,map_zero]

theorem evaluation_alternating (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 : K) :
    (alternating b s r).map (evaluation s0 r0)=
      SourceAlternating.rr
        (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alternating,SourceAlternating.rr,sourceBase,SkewProduct.skew,PhysicalSource.G,PhysicalSource.G0,k,
      Matrix.map_apply,map_add,map_sub,map_mul,map_neg] <;> ring

theorem evaluation_tiny (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 : K) :
    (sourceTiny b s r).map (evaluation s0 r0)=
      SourceAlternating.tiny
        (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceTiny,EvenPencilFrame.rightEntries,frame,
      SourceAlternating.tiny,sourceBase,SkewProduct.skew,
      Matrix.map_apply,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_zero,k] <;> ring

theorem evaluation_sourceAdjugate (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 : K) :
    (sourceAdjugate b s r).map (evaluation s0 r0)=
      PfaffianAdjugate.adj (SourceAlternating.entries
        (SourceAlternating.tiny
          (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r)))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceAdjugate,EvenPencilFrame.rightEntries,frame,
      SourceAlternating.tiny,SourceAlternating.entries,sourceBase,
      PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew,
      Matrix.map_apply,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one,map_zero,k] <;> ring

private theorem evaluation_rightSource (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 x y : K) :
    (rightSource b s r x y).map (evaluation s0 r0)=
      PhysicalPencilAlternatingTransfer.rightSource
        (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r)) x y := by
  rw [rightSource,evaluation_smul,evaluation_constant,
    Matrix.map_mul,Matrix.map_mul,evaluation_leftFrame,
    evaluation_constantMatrix,evaluation_transfer] <;> rfl

theorem evaluation_leftMatrix (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 x y : K) :
    (leftMatrix b s r x y).map (evaluation s0 r0)=
      PhysicalPencilAlternatingTransfer.leftNumerator
        (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r)) x y := by
  rw [leftMatrix,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,
    evaluation_constantMatrix,evaluation_tiny,evaluation_alternating,
    evaluation_constantMatrix] <;> first | rfl | (intro a₁ a₂; exact map_sub (evaluation s0 r0) a₁ a₂)

theorem evaluation_rightMatrix (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 x y : K) :
    (rightMatrix b s r x y).map (evaluation s0 r0)=
      PhysicalPencilAlternatingTransfer.rightNumerator
        (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r)) x y := by
  rw [rightMatrix,Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,
    evaluation_constantMatrix,evaluation_rightSource,
    evaluation_constantMatrix,evaluation_sourceAdjugate] <;> first | rfl | (intro a₁ a₂; exact map_sub (evaluation s0 r0) a₁ a₂)

private theorem evaluation_trace (s r : K) (M : MatrixPolynomial (K := K)) :
    evaluation s r (Matrix.trace M)=Matrix.trace (M.map (evaluation s r)) := by
  simp only [Matrix.trace,Matrix.diag,map_sum,Matrix.map_apply]

private theorem evaluation_transpose (s r : K) (M : MatrixPolynomial (K := K)) :
    M.transpose.map (evaluation s r)=(M.map (evaluation s r)).transpose := rfl

theorem evaluation_numerator (b : Base K) (s r : Bivariate (K := K))
    (s0 r0 : K) (i j : Fin 4) :
    evaluation s0 r0 (numerator b s r i j)=
      ReceivingCofactorFrame.numeratorCoefficient
        (sourceBase b (evaluation s0 r0 s) (evaluation s0 r0 r)) i j := by
  rw [numerator,evaluation_trace,Matrix.map_mul,evaluation_transpose,
    map_adjCoeff,map_adjCoeff,evaluation_leftMatrix,evaluation_leftMatrix,
    evaluation_rightMatrix,evaluation_rightMatrix] <;> rfl

/-- Formal coefficient verification is evaluated at the unchanged
original source, including its original simultaneous sign flip. -/
theorem evaluation_difference (b : Base K) (i j : Fin 4) :
    evaluation b.s b.r (difference b i j)=
      ReceivingCofactorFrame.numeratorDifference b i j := by
  rw [difference,map_sub,evaluation_numerator,evaluation_numerator]
  simp only [evaluation_sVar,evaluation_rVar,map_neg] <;> rfl

def product00 (b : Base K) (s r : Bivariate (K := K)) :
    MatrixPolynomial (K := K) :=
  leftMatrix b s r 0 b.A*(rightMatrix b s r 0 b.A).transpose

def product01 (b : Base K) (s r : Bivariate (K := K)) :
    MatrixPolynomial (K := K) :=
  leftMatrix b s r 0 b.A*(rightMatrix b s r (-1) 0).transpose

def product11 (b : Base K) (s r : Bivariate (K := K)) :
    MatrixPolynomial (K := K) :=
  leftMatrix b s r (-1) 0*(rightMatrix b s r (-1) 0).transpose

/-- The 03 coefficient needs one ordinary adjugate of the source word. -/
theorem numerator03_single_adjugate (b : Base K)
    (s r : Bivariate (K := K)) :
    numerator b s r 0 3=Matrix.trace (adj4 (product01 b s r)) := by
  rw [numerator,AdjugateCoefficientTrace.coefficient_zero,
    AdjugateCoefficientTrace.coefficient_three]
  exact AdjugateCoefficientTrace.adjugate_product _ _

/-- The 13 coefficient is an ordinary first adjugate-pencil coefficient. -/
theorem numerator13_single_adjugate (b : Base K)
    (s r : Bivariate (K := K)) :
    numerator b s r 1 3=
      Matrix.trace (adjCoeff (product01 b s r) (product11 b s r) 1) := by
  rw [numerator,AdjugateCoefficientTrace.coefficient_three]
  exact AdjugateCoefficientTrace.fixed_right _ _ _ 1

/-- The 02 coefficient is an ordinary second adjugate-pencil coefficient. -/
theorem numerator02_single_adjugate (b : Base K)
    (s r : Bivariate (K := K)) :
    numerator b s r 0 2=
      Matrix.trace (adjCoeff (product00 b s r) (product01 b s r) 2) := by
  rw [numerator,AdjugateCoefficientTrace.coefficient_zero]
  exact AdjugateCoefficientTrace.fixed_left _ _ _ 2

end
end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourcePolynomial
