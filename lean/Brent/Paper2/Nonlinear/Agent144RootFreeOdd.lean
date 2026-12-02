import Brent.Paper2.Nonlinear.Agent95MarkedDefect1
import Brent.Paper2.Nonlinear.Agent76FinalClosureSquareRow
import Brent.Paper2.Residual.ActualReceiverBlockCertificate

/-! Root-free compression of the actual marked D1 numerator.

The first cross identity makes the norm pencil balanced: the actual
odd receiving generator has an invertible upper off-diagonal block.
Consequently the full eight-dimensional norm adjugate can be replaced
by two four-dimensional cofactors, with a certified nonzero weight.
The remaining two block equalities are explicit physical equations;
their vanishing is not inferred from the anchor or asserted here. -/
namespace Brent.Paper2.Nonlinear.Agent144RootFreeOdd
open Residual Receiving
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentFinal
open Agent72MarkedOdd (B C defect1 adjNorm)
open RelativeSourceSubstitution (ctx)
open RelativeSpectralCoordinates (Graded det_unit_of_regular)
open CubicBalance (even balanced blockAt blockAt_mul off_zero)
open ActualReceiverBlockCertificate
noncomputable section
local instance : DecidableEq FormalField := Classical.decEq _

/-- This is a nonvanishing test only, over the actual rational anchor.
The upper odd block is invertible (also a consequence of cyclicity
of the first row of the odd generator). -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper_anchor_nonzero :
    (blockAt ActualReceiverCyclic.anchorGenerator 0 1).det ≠ 0 := by
  decide

theorem upper_regular :
    RegularAt.MatAt ctx (blockAt B 0 1)
      (blockAt ActualReceiverCyclic.anchorGenerator 0 1) :=
  fun i j => ActualReceiverCyclic.gen_regular _ _

theorem upper_nonzero : (blockAt B 0 1).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det (blockAt B 0 1)).mp
    (det_unit_of_regular ctx upper_regular upper_anchor_nonzero)).ne_zero

theorem Z_even : even Z := by
  intro i j hij
  have h : Graded 0 Z := Agent76FinalClosure.slice_grade 0
  apply h i j
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem norm_even : even normMatrix := by
  unfold normMatrix
  exact CubicBalance.even_add
    (CubicBalance.even_add (CubicBalance.even_mul Z_even Z_even)
      (CubicBalance.even_smul _ Z_even))
    (CubicBalance.even_smul _ CubicBalance.even_one)

/-- Unlike the original inverse formula, this balance is obtained
on the marked field from the first cross identity alone. -/
theorem norm_balanced (h : Commute Z B) : balanced normMatrix :=
  CubicBalance.balanced_intertwiner normMatrix B norm_even upper_nonzero
    (Agent95MarkedDefect1.norm_commutes_B h)

def q : FormalField := (Receiving.block normMatrix 0).det

theorem q_nonzero : q ≠ 0 :=
  block_det_nonzero normMatrix norm_even norm_nonzero 0

def J : FM := blockAdj normMatrix

theorem J_even : even J := blockAdj_even normMatrix

/-- Exact adjugate compression, without a root choice or a division
by the unknown commutator. -/
theorem adjugate_compression (h : Commute Z B) :
    q • adjNorm = normMatrix.det • J := by
  rw [adjNorm, ActualReceiverRemainder.adj_eq_scaled _ norm_nonzero]
  unfold J
  rw [blockAdj_scaled normMatrix norm_even (norm_balanced h) norm_nonzero]
  simp only [smul_smul]
  unfold q
  rw [mul_comm]

def compactDefect : FM := B*J*C-C*J*B

theorem defect_compression (h : Commute Z B) :
    q • defect1 = normMatrix.det • compactDefect := by
  unfold defect1 compactDefect
  calc
    _ = B*(q • adjNorm)*C-C*(q • adjNorm)*B := by
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    _ = _ := by
      rw [adjugate_compression h]
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem defect1_iff_compact (h : Commute Z B) :
    defect1 = 0 ↔ compactDefect = 0 := by
  constructor
  · intro hz
    have he := defect_compression h
    rw [hz, smul_zero] at he
    ext i j
    have e := congrFun (congrFun he i) j
    change 0 = normMatrix.det * compactDefect i j at e
    exact (mul_eq_zero.mp e.symm).resolve_left norm_nonzero
  · intro hz
    have he := defect_compression h
    rw [hz, smul_zero] at he
    ext i j
    have e := congrFun (congrFun he i) j
    change q * defect1 i j = 0 at e
    exact (mul_eq_zero.mp e).resolve_left q_nonzero

theorem B_diag (g : Fin 2) : blockAt B g g = 0 := by
  ext i j
  change B (Fin.ofNat 8 (4*g.val+i.val))
    (Fin.ofNat 8 (4*g.val+j.val)) = 0
  apply ActualReceiverCyclic.gen_grade
  fin_cases g <;> fin_cases i <;> fin_cases j <;> decide

theorem C_diag (g : Fin 2) : blockAt C g g = 0 := by
  ext i j
  change C (Fin.ofNat 8 (4*g.val+i.val))
    (Fin.ofNat 8 (4*g.val+j.val)) = 0
  have hg : Graded 1 C := Agent76FinalClosure.slice_grade 3
  apply hg
  fin_cases g <;> fin_cases i <;> fin_cases j <;> decide

abbrev M4 := Matrix (Fin 4) (Fin 4) FormalField

/-- A parity-supported odd-even-odd product has exactly one block
path per diagonal block and no off-diagonal path. -/
theorem odd_triple_blocks (U V : FM)
    (hu : ∀ g : Fin 2, blockAt U g g = 0)
    (hv : ∀ g : Fin 2, blockAt V g g = 0) (g k : Fin 2) :
    blockAt (U*J*V) g k =
      if g=k then
        blockAt U g (CrossPolynomialOperator.other g) *
          Receiving.block J (CrossPolynomialOperator.other g) *
          blockAt V (CrossPolynomialOperator.other g) g
      else 0 := by
  rw [blockAt_mul, blockAt_mul U J g 0, blockAt_mul U J g 1]
  fin_cases g <;> fin_cases k <;>
    simp [CrossPolynomialOperator.other, hu, hv,
      off_zero J J_even 0 1 (by decide),
      off_zero J J_even 1 0 (by decide)] <;> rfl

/-- The only surviving blocks of the actual compressed numerator,
written directly in terms of the physical marked slices and the
opposite four-dimensional norm cofactor. -/
def blockDefect (g : Fin 2) : M4 :=
  let t := CrossPolynomialOperator.other g
  blockAt B g t * (Receiving.block normMatrix t).adjugate * blockAt C t g -
  blockAt C g t * (Receiving.block normMatrix t).adjugate * blockAt B t g

theorem blockDefect_binding (g k : Fin 2) :
    blockAt compactDefect g k = if g=k then blockDefect g else 0 := by
  change blockAt (B*J*C) g k - blockAt (C*J*B) g k = _
  rw [odd_triple_blocks B C B_diag C_diag g k,
    odd_triple_blocks C B C_diag B_diag g k]
  by_cases h : g=k
  · simp only [h, if_true, blockDefect, J, blockAdj_diagonal]
  · simp [h]

theorem compact_zero_iff_blocks :
    compactDefect = 0 ↔ ∀ g : Fin 2, blockDefect g = 0 := by
  constructor
  · intro hz g
    have he := blockDefect_binding g g
    rw [hz, if_pos rfl] at he
    exact he.symm
  · intro hz
    apply ActualDonorDivision.full_eq_of_blocks
    intro g k
    rw [blockDefect_binding]
    by_cases h : g=k
    · simp [h, hz g, blockAt]
    · simp [h, blockAt]

/-- Direct two-cofactor certificate for D1. No D0, ordered-root
extension, second cross equation or generic rank operator enters. -/
theorem defect1_iff_block_certificate (h : Commute Z B) :
    defect1 = 0 ↔ ∀ g : Fin 2, blockDefect g = 0 :=
  (defect1_iff_compact h).trans compact_zero_iff_blocks

end
end Brent.Paper2.Nonlinear.Agent144RootFreeOdd
