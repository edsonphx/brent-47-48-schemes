import Brent.Paper2.Nonlinear.SourceAlternatingGraphScalars
import Brent.Paper2.Nonlinear.SourceAlternatingGraphCore

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sourceRow_shape (b : Base K) (h : Fin 2) :
    sourceRow b h=shape b*Matrix.diagonal (rowDiagonal b h) := by
  fin_cases h
  · simpa only [sourceRow,if_pos rfl] using row0_shape b
  · simpa [sourceRow] using row1_shape b

theorem sourceRow_entry (b : Base K) (h : Fin 2) (i j : Fin 4) :
    sourceRow b h i j=shape b i j*rowDiagonal b h j := by
  rw [sourceRow_shape,Matrix.mul_diagonal]

theorem sourceRow_transpose_entry (b : Base K) (h : Fin 2) (i j : Fin 4) :
    (sourceRow b h).transpose i j= -shape b i j*rowDiagonal b h i := by
  simp only [Matrix.transpose_apply,sourceRow_entry]
  have hs := congrArg (fun M : M4 (K := K) => M i j) (shape_transpose b)
  simp only [Matrix.transpose_apply,Matrix.neg_apply] at hs
  rw [hs]

theorem weightedGraph_split (b : Base K) (i j : Fin 4) :
    weightedGraph b i j=shape b i j*(graphLeft b i+graphRight b j)+
      core b i j*graphCore b i j := by
  simp only [weightedGraph,graphTerm,Matrix.add_apply,Matrix.sub_apply,
    Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Pi.mul_apply,sourceRow_transpose_entry,sourceRow_entry,
    rd_core,cross_core,square_core]
  unfold graphLeft graphRight graphCore
  ring

theorem weightedGraph_factor (b : Base K) :
    weightedGraph b=(pairingScalar b*graphScalar b) • shape b := by
  ext i j
  rw [weightedGraph_split,graphLeft_value,graphRight_value,graphCore_zero,
    mul_zero,add_zero,graph_value_sum]
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

end Brent.Paper2.Nonlinear.SourceAlternating
