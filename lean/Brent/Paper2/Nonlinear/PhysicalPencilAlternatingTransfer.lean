import Brent.Paper2.Nonlinear.AlternatingPencilForms
import Brent.Paper2.Nonlinear.PairedPencilAlternatingTransfer
import Brent.Paper2.Nonlinear.ReceivingAdjugateFrame

/-! The original receiving pencil transferred through its original
alternating forms. The common source factor remains explicit on both
sides, and all graph scalars stay opaque in the matrix identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalPencilAlternatingTransfer
open PhysicalSource DonorPolynomial SourceAlternating
open ReceivingAdjugateFrame (divisor rowGauge graphQuotient)
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def normalForm (b : Base K) : M4 (K := K) :=
  SkewProduct.skew (EvenPencilFrame.leftEntries (evenPencilFrame b))

def rowComplement (b : Base K) : M4 (K := K) :=
  Matrix.diagonal
    ![G b*b.w*(b.w+b.z),b.w*(b.w+b.z),b.z*G b*(b.w+b.z),b.z*G b*b.w]

def spin (b : Base K) (x y : K) : M4 (K := K) :=
  Matrix.diagonal
    ![-(b.A*(b.T+1)*x-(b.A-b.T)*y),(b.A-b.T)*x+(b.T+1)*y,-y,x]

def rightSource (b : Base K) (x y : K) : M4 (K := K) :=
  (2*b.A*b.T) •
    (EvenPencilFrame.leftFrame (evenPencilFrame b) *
      Matrix.diagonal (evenPencilDirections b x y) *
        EvenPencilFrame.transfer (evenPencilFrame b))

theorem tiny_entries (b : Base K) :
    entries (tiny b)=EvenPencilFrame.rightEntries (evenPencilFrame b) := by
  ext i
  fin_cases i <;>
    simp [entries,tiny,EvenPencilFrame.rightEntries,evenPencilFrame,
      SkewProduct.skew,k] <;> ring

theorem tiny_binding (b : Base K) :
    tiny b=SkewProduct.skew (EvenPencilFrame.rightEntries (evenPencilFrame b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiny,EvenPencilFrame.rightEntries,evenPencilFrame,SkewProduct.skew,k] <;> ring

theorem rr_row_binding (b : Base K) :
    rr b*rowGauge b=rowComplement b*normalForm b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rr,rowGauge,SourceEvenDet.recvWeight,rowComplement,normalForm,
      EvenPencilFrame.leftEntries,evenPencilFrame,SkewProduct.skew,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.vecMul,dotProduct,
      Fin.sum_univ_four] <;> ring

theorem source_left (b : Base K) (x y : K) :
    normalForm b*(x • smallH0 b+y • smallH1 b)=
      divisor b • (spin b x y*tiny b) := by
  rw [reduced_even_paired_frame]
  have h := EvenPencilFrame.left_pencil_transfer (evenPencilFrame b)
    (by rfl) x y ((b.A-b.T)*x+(b.T+1)*y) (b.A*(b.T+1)*x-(b.A-b.T)*y)
  simpa only [normalForm,spin,divisor,tiny_binding,evenPencilFrame_volume] using h

theorem source_right (b : Base K) (x y : K) :
    (x • smallH0 b+y • smallH1 b)*PfaffianAdjugate.adj (entries (tiny b))=
      divisor b • rightSource b x y := by
  rw [tiny_entries,reduced_even_paired_frame,EvenPencilFrame.right_pencil_transfer,
    evenPencilFrame_energy]
  simp only [divisor,rightSource,evenPencilDirections,smul_smul]
  congr 1
  ring

def combination (b : Base K) (x y : K) : M4 (K := K) :=
  x • SourceEvenDet.recvP b 0+y • SourceEvenDet.recvP b 1

def graphDiagonal (b : Base K) (x y : K) : M4 (K := K) :=
  x • Matrix.diagonal (graphQuotient b 0)+y • Matrix.diagonal (graphQuotient b 1)

theorem combination_binding (b : Base K) (x y : K) :
    combination b x y=
      rowGauge b*(x • smallH0 b+y • smallH1 b)-divisor b • graphDiagonal b x y := by
  ext i j
  by_cases hij : i=j <;>
    simp [combination,graphDiagonal,rowGauge,SourceEvenDet.recvP,
      DonorPolynomial.smallH,ReceivingAdjugateFrame.graph_factor,
      Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hij] <;> ring

def leftNumerator (b : Base K) (x y : K) : M4 (K := K) :=
  rowComplement b*spin b x y*tiny b-rr b*graphDiagonal b x y

def rightNumerator (b : Base K) (x y : K) : M4 (K := K) :=
  rowGauge b*rightSource b x y-
    graphDiagonal b x y*PfaffianAdjugate.adj (entries (tiny b))

theorem left_transfer (b : Base K) (x y : K) :
    rr b*combination b x y=divisor b • leftNumerator b x y := by
  rw [combination_binding,Matrix.mul_sub,Matrix.mul_smul,
    ← Matrix.mul_assoc,rr_row_binding,Matrix.mul_assoc,source_left]
  simp only [leftNumerator,Matrix.mul_smul,smul_sub,Matrix.mul_assoc]

theorem right_transfer (b : Base K) (x y : K) :
    combination b x y*PfaffianAdjugate.adj (entries (tiny b))=
      divisor b • rightNumerator b x y := by
  rw [combination_binding,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,source_right]
  simp only [rightNumerator,Matrix.mul_smul,smul_sub]

theorem rr_pf (b : Base K) :
    SkewProduct.pf (entries (rr b))=
      (-b.r*G b*b.w*(b.w+b.z))*divisor b := by
  simp [entries,rr,SkewProduct.skew,SkewProduct.pf,divisor]
  ring

theorem tiny_pf (b : Base K) :
    SkewProduct.pf (entries (tiny b))=(4*b.r*b.A*b.T)*divisor b := by
  rw [tiny_entries,EvenPencilFrame.right_pf,evenPencilFrame_energy]
  dsimp only [divisor,evenPencilFrame]
  ring

theorem tiny_transpose (b : Base K) : (tiny b).transpose= -tiny b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiny,SkewProduct.skew,Matrix.transpose_apply,Matrix.neg_apply]

end Brent.Paper2.Nonlinear.Receiving.PhysicalPencilAlternatingTransfer
