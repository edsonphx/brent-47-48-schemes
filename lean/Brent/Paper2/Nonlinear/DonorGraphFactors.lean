import Brent.Paper2.Nonlinear.DonorGraphCofactors

/-! Explicit common graph and source factors of the original donor
reference. The factorizations are polynomial identities; they do not
divide by a source parameter or require it to be nonzero. -/
namespace Brent.Paper2.Nonlinear.DonorGraphPolynomial
open PhysicalSource DonorPolynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def donorSourceArea (b : Base K) : K := (b.s+b.r)*(b.s*b.r+1)

def evenRowCore (b : Base K) : Fin 4 → Bivariate (K := K) :=
  ![graphG b,1,(wVar+zVar)*(zVar+2),wVar*(zVar+2)]

def evenDiagonalCore (b : Base K) (h : Fin 4) : Fin 4 → Bivariate (K := K) :=
  let A := constant b.A; let T := constant b.T
  let z := zVar (K := K); let w := wVar (K := K)
  if h=0 then
    ![-A*w*(A-T)*graphF b,-A*w*(T+1),
      A*z*((T+1)^2*w*(z+2)-4*T),A*w*z*(A-T)*(T+1)*(z+2)]
  else
    ![(T+1)*(w+z)*graphW b,(A-T)*(w+z),
      -z*(A-T)*(T+1)*(w+z)*(z+2),-z*graphL b]

def evenCore (b : Base K) (h : Fin 4) : MatrixPolynomial (K := K) :=
  fun i j => evenRowCore b i*constant (smallH b h i j)-
    if i=j then constant (donorSourceArea b)*evenDiagonalCore b h i else 0

def sourceAdjugateCore (b : Base K) (i j : Fin 4) : K :=
  8*b.A*b.T*(b.A-b.T)*(b.T+1)*
    DonorReferenceCofactors.rightKernel b i*DonorReferenceCofactors.leftKernel b j

def primitiveDiagonalCofactor (b : Base K) (i : Fin 4) : Bivariate (K := K) :=
  let a := i.succAbove (0 : Fin 3)
  let c := i.succAbove (1 : Fin 3)
  let d := i.succAbove (2 : Fin 3)
  let r := evenRowCore b
  let e := evenDiagonalCore b 1
  let H := smallH1 b
  let U := constant (donorSourceArea b)
  U*r a*r c*r d*constant (sourceAdjugateCore b i i)-
    e a*r c*r d*constant (SmallDet.principal2 H c d)-
    e c*r a*r d*constant (SmallDet.principal2 H a d)-
    e d*r a*r c*constant (SmallDet.principal2 H a c)+
    U*e a*e c*r d*constant (H d d)+U*e a*e d*r c*constant (H c c)+
    U*e c*e d*r a*constant (H a a)-U^2*e a*e c*e d

def primitiveOffDiagonalCofactor (b : Base K) (i j : Fin 4) : Bivariate (K := K) :=
  let a := (WeightedDiagonalAdjugate.otherPair i j).1
  let c := (WeightedDiagonalAdjugate.otherPair i j).2
  let r := evenRowCore b
  let e := evenDiagonalCore b 1
  let H := smallH1 b
  let U := constant (donorSourceArea b)
  U*r i*r a*r c*constant (sourceAdjugateCore b i j)+
    e a*r i*r c*constant (WeightedDiagonalAdjugate.mixedMinor H i j c)+
    e c*r i*r a*constant (WeightedDiagonalAdjugate.mixedMinor H i j a)-
    U*e a*e c*r i*constant (H i j)

def primitiveReferenceCofactors (b : Base K) : MatrixPolynomial (K := K) :=
  fun i j => if i=j then primitiveDiagonalCofactor b i else
    primitiveOffDiagonalCofactor b i j

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem rowWeights_graph_factor (b : Base K) (i : Fin 4) :
    rowWeights b i=(zVar+1)*evenRowCore b i := by
  fin_cases i <;> simp [rowWeights,evenRowCore] <;> ring

theorem diagonalGraph_zero_factor (b : Base K) (i : Fin 4) :
    diagonalGraph b 0 i=(zVar+1)*constant (donorSourceArea b)*
      evenDiagonalCore b 0 i := by
  fin_cases i <;> simp [diagonalGraph,evenDiagonalCore,donorSourceArea] <;> ring

theorem diagonalGraph_reference_factor (b : Base K) (i : Fin 4) :
    diagonalGraph b 1 i=(zVar+1)*constant (donorSourceArea b)*
      evenDiagonalCore b 1 i := by
  fin_cases i <;> simp [diagonalGraph,evenDiagonalCore,donorSourceArea] <;> ring

theorem matrix_zero_graph_factor (b : Base K) :
    matrix b 0=(zVar (K := K)+1) • evenCore b 0 := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;>
    simp only [matrix,evenCore,rowWeights_graph_factor,
      diagonalGraph_zero_factor,Matrix.smul_apply,smul_eq_mul,hij,ite_true,ite_false] <;>
    ring

theorem matrix_reference_graph_factor (b : Base K) :
    matrix b 1=(zVar (K := K)+1) • evenCore b 1 := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;>
    simp only [matrix,evenCore,rowWeights_graph_factor,
      diagonalGraph_reference_factor,Matrix.smul_apply,smul_eq_mul,hij,ite_true,ite_false] <;>
    ring

theorem sourceCofactor_area_factor (b : Base K) (i j : Fin 4) :
    sourceCofactor b i j=(donorSourceArea b)^2*sourceAdjugateCore b i j := by
  change 8*b.A*b.T*(b.A-b.T)*(b.T+1)*(donorSourceArea b)^2*
      DonorReferenceCofactors.rightKernel b i*DonorReferenceCofactors.leftKernel b j = _
  unfold sourceAdjugateCore
  ring

private theorem constant_sourceCofactor (b : Base K) (i j : Fin 4) :
    constant (sourceCofactor b i j)=
      (constant (donorSourceArea b))^2*constant (sourceAdjugateCore b i j) := by
  rw [sourceCofactor_area_factor]
  simp only [constant,map_mul,map_pow]

/-- The complete cofactor matrix has the source-area factor and three
copies of the common even graph factor, also at their zero loci. -/
theorem reference_adjugate_graph_factor (b : Base K) :
    adjugate (matrix b 1)=
      ((zVar+1)^3*constant (donorSourceArea b)) • primitiveReferenceCofactors b := by
  rw [compact_reference_adjugate]
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;>
    simp only [compactReferenceCofactors,primitiveReferenceCofactors,
      Matrix.smul_apply,smul_eq_mul,hij,ite_true,ite_false,
      compactDiagonalCofactor,compactOffDiagonalCofactor,
      primitiveDiagonalCofactor,primitiveOffDiagonalCofactor,
      rowWeights_graph_factor,diagonalGraph_reference_factor,constant_sourceCofactor] <;>
    ring

theorem donorSourceArea_flip (b : Base K) :
    donorSourceArea (PhysicalSource.flip b)= -donorSourceArea b := by
  simp only [donorSourceArea,PhysicalSource.flip]
  ring

theorem zero_word_graph_factor (b : Base K) (h : Fin 4) :
    word b 0 h=((zVar+1)^4*constant (donorSourceArea b)) •
      (evenCore b 0*primitiveReferenceCofactors b*matrix b h) := by
  have hn : nextBase b 0=b := rfl
  rw [word,hn,matrix_zero_graph_factor,reference_adjugate_graph_factor]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

end
end Brent.Paper2.Nonlinear.DonorGraphPolynomial
