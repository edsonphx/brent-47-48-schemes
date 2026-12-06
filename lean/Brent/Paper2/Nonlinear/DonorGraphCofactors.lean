import Brent.Paper2.Nonlinear.DonorGraphPolynomial
import Brent.Paper2.Nonlinear.DonorReferenceCofactors
import Brent.Paper2.Nonlinear.WeightedDiagonalAdjugate

/-! The original donor reference cofactors with the four-parameter source
minors retained as polynomial coefficients. This is an exact rewriting of
the same reference matrix used by the donor words. -/
namespace Brent.Paper2.Nonlinear.DonorGraphPolynomial
open PhysicalSource DonorPolynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def embedding : K →+* Bivariate (K := K) :=
  Polynomial.C.comp Polynomial.C

private theorem embedding_apply (a : K) : embedding a=constant a := rfl

def sourceReference (b : Base K) : MatrixPolynomial (K := K) :=
  (smallH1 b).map (embedding (K := K))

def sourceCofactor (b : Base K) (i j : Fin 4) : K :=
  DonorReferenceCofactors.scale b*DonorReferenceCofactors.rightKernel b i*
    DonorReferenceCofactors.leftKernel b j

private theorem source_reference_apply (b : Base K) (i j : Fin 4) :
    sourceReference b i j=constant (smallH1 b i j) := rfl

private theorem source_reference_adjugate (b : Base K) (i j : Fin 4) :
    (sourceReference b).adjugate i j=constant (sourceCofactor b i j) := by
  change ((embedding (K := K)).mapMatrix (smallH1 b)).adjugate i j = _
  rw [← RingHom.map_adjugate,DonorReferenceCofactors.reference_adjugate]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,embedding_apply,sourceCofactor,mul_assoc]

private theorem source_reference_principal2 (b : Base K) (i j : Fin 4) :
    SmallDet.principal2 (sourceReference b) i j=
      constant (SmallDet.principal2 (smallH1 b) i j) := by
  change SmallDet.principal2 ((smallH1 b).map (embedding (K := K))) i j =
    embedding (SmallDet.principal2 (smallH1 b) i j)
  simp only [SmallDet.principal2,Matrix.map_apply,
    map_mul (embedding (K := K)),map_sub (embedding (K := K))]

private theorem source_reference_mixed_minor (b : Base K) (i j a : Fin 4) :
    WeightedDiagonalAdjugate.mixedMinor (sourceReference b) i j a=
      constant (WeightedDiagonalAdjugate.mixedMinor (smallH1 b) i j a) := by
  change WeightedDiagonalAdjugate.mixedMinor
      ((smallH1 b).map (embedding (K := K))) i j a =
    embedding (WeightedDiagonalAdjugate.mixedMinor (smallH1 b) i j a)
  simp only [WeightedDiagonalAdjugate.mixedMinor,Matrix.map_apply,
    map_mul (embedding (K := K)),map_sub (embedding (K := K))]

def compactDiagonalCofactor (b : Base K) (i : Fin 4) : Bivariate (K := K) :=
  let a := i.succAbove (0 : Fin 3)
  let c := i.succAbove (1 : Fin 3)
  let d := i.succAbove (2 : Fin 3)
  let r := rowWeights b
  let e := diagonalGraph b 1
  let H := smallH1 b
  r a*r c*r d*constant (sourceCofactor b i i)-
    e a*r c*r d*constant (SmallDet.principal2 H c d)-
    e c*r a*r d*constant (SmallDet.principal2 H a d)-
    e d*r a*r c*constant (SmallDet.principal2 H a c)+
    e a*e c*r d*constant (H d d)+e a*e d*r c*constant (H c c)+
    e c*e d*r a*constant (H a a)-e a*e c*e d

def compactOffDiagonalCofactor (b : Base K) (i j : Fin 4) : Bivariate (K := K) :=
  let a := (WeightedDiagonalAdjugate.otherPair i j).1
  let c := (WeightedDiagonalAdjugate.otherPair i j).2
  let r := rowWeights b
  let e := diagonalGraph b 1
  let H := smallH1 b
  r i*r a*r c*constant (sourceCofactor b i j)+
    e a*r i*r c*constant (WeightedDiagonalAdjugate.mixedMinor H i j c)+
    e c*r i*r a*constant (WeightedDiagonalAdjugate.mixedMinor H i j a)-
    e a*e c*r i*constant (H i j)

def compactReferenceCofactors (b : Base K) : MatrixPolynomial (K := K) :=
  fun i j => if i=j then compactDiagonalCofactor b i else compactOffDiagonalCofactor b i j

set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

/-- The factored source cofactors give the complete original graph-reference
adjugate, including every graph-dependent diagonal correction. -/
theorem compact_reference_adjugate (b : Base K) :
    adjugate (matrix b 1)=compactReferenceCofactors b := by
  rw [adjugate_eq]
  have hm : matrix b 1=WeightedDiagonalAdjugate.weighted
      (sourceReference b) (rowWeights b) (diagonalGraph b 1) := by
    apply Matrix.ext
    intro i j
    rfl
  rw [hm,WeightedDiagonalAdjugate.weighted_adjugate]
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;>
    simp only [WeightedDiagonalAdjugate.cofactorExpansion,
      compactReferenceCofactors,hij,ite_true,ite_false,
      WeightedDiagonalAdjugate.diagonalCofactor,compactDiagonalCofactor,
      WeightedDiagonalAdjugate.offDiagonalCofactor,compactOffDiagonalCofactor,
      source_reference_adjugate,source_reference_principal2,
      source_reference_mixed_minor,source_reference_apply]

end
end Brent.Paper2.Nonlinear.DonorGraphPolynomial
