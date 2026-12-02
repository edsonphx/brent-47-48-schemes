import Brent.Paper2.Nonlinear.GraphOddFirstJet
import Brent.Paper2.Nonlinear.DiagonalClosureVertex
import Brent.Paper2.Nonlinear.RegularDualNumberTransport

/-! The physical cross first jet is an actual commutation identity
over dual numbers after normalization by the moving even vertex
reference. Both the reference velocity and both parity blocks are
retained. This is the common reference used for diagonal transport. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphNormalizedVertexJets
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary DiagonalClosure
open FirstJetNormalizedDiagonal FirstJetCrossPhysical
open FirstJetTrace (evenIndex scaledEvenDot)
open ActualNumerators (oddIndex)
open CubicBalance (blockAt blockAt_mul)
open ModularRegularAt (matrixJet matrixJet_mul)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
noncomputable section
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => (physicalBase o).physical
local notation "t" => rulingRatio (physicalBase o)

private theorem block_add (A B : M8 (K:=L o)) (g k : Fin 2) :
    blockAt (A+B) g k=blockAt A g k+blockAt B g k := rfl
private theorem block_sub (A B : M8 (K:=L o)) (g k : Fin 2) :
    blockAt (A-B) g k=blockAt A g k-blockAt B g k := rfl
private theorem block_smul (a : L o) (A : M8 (K:=L o)) (g k : Fin 2) :
    blockAt (a • A) g k=a • blockAt A g k := rfl

private theorem matrix_eq_of_blocks (A B : M8 (K:=L o))
    (h : ∀ g k : Fin 2,blockAt A g k=blockAt B g k) : A=B := by
  ext i j
  let g : Fin 2 := ⟨i.val/4,by have hi := i.isLt; omega⟩
  let k : Fin 2 := ⟨j.val/4,by have hj := j.isLt; omega⟩
  let a : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
  let c : Fin 4 := ⟨j.val%4,Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat 8 (4*g.val+a.val)=i := by
    apply Fin.ext
    dsimp [g,a,Fin.ofNat]
    have hh := i.isLt
    omega
  have hj : Fin.ofNat 8 (4*k.val+c.val)=j := by
    apply Fin.ext
    dsimp [k,c,Fin.ofNat]
    have hh := j.isLt
    omega
  have hh := congrArg (fun M : M4 (K:=L o) => M a c) (h g k)
  change A (Fin.ofNat 8 (4*g.val+a.val)) (Fin.ofNat 8 (4*k.val+c.val))=
    B (Fin.ofNat 8 (4*g.val+a.val)) (Fin.ofNat 8 (4*k.val+c.val)) at hh
  simpa only [hi,hj] using hh

def reference : M8 (K:=L o) := OriginalTotal.shiftFromPhysical p 1
def referenceInverse : M8 (K:=L o) :=
  Matrix.diagonal (fun i => (PhysicalSource.E p 1 (Fin.ofNat 4 i.val))⁻¹)

private theorem reference_diagonal : reference o=
    Matrix.diagonal (fun i : Fin 8 => PhysicalSource.E p 1 (Fin.ofNat 4 i.val)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reference,OriginalTotal.shiftFromPhysical,PhysicalSource.graded,
      PhysicalSource.diag,ActualDonorCompatibility.E_flip,Matrix.diagonal_apply,Fin.ofNat]

theorem reference_inverse_pair :
    reference o*referenceInverse o=1 ∧ referenceInverse o*reference o=1 := by
  rw [reference_diagonal]
  constructor <;> ext i j <;> by_cases hij : i=j
  all_goals
    first
    | subst j
      simp [referenceInverse,Matrix.diagonal_mul,Matrix.mul_diagonal,
        GraphPhysicalFirstJet.E1_nonzero o]
    | simp [referenceInverse,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.diagonal_apply,Matrix.one_apply,hij]

private theorem shift_even_blocks (h g k : Fin 2) :
    blockAt (OriginalTotal.shiftFromPhysical p (evenIndex h)) g k=
      if g=k then Matrix.diagonal (PhysicalSource.E p (evenIndex h)) else 0 := by
  ext i j
  fin_cases h <;> fin_cases g <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [OriginalTotal.shiftFromPhysical,PhysicalSource.graded,PhysicalSource.diag,
      ActualDonorCompatibility.E_flip,evenIndex,blockAt,Matrix.diagonal_apply,Fin.ofNat]

private theorem shift_odd_blocks (h g k : Fin 2) :
    blockAt (OriginalTotal.shiftFromPhysical p (oddIndex h)) g k=
      if g=k then 0 else Matrix.diagonal (PhysicalSource.E p (oddIndex h)) := by
  ext i j
  fin_cases h <;> fin_cases g <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [OriginalTotal.shiftFromPhysical,PhysicalSource.graded,PhysicalSource.diag,
      ActualDonorCompatibility.E_flip,oddIndex,blockAt,Matrix.diagonal_apply,Fin.ofNat]

private theorem inverse_blocks (g k : Fin 2) :
    blockAt (referenceInverse o) g k=if g=k then invDiag p else 0 := by
  ext i j
  fin_cases g <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [referenceInverse,invDiag,blockAt,Matrix.diagonal_apply,Fin.ofNat]

private theorem even_dot_block_off (h g k : Fin 2) (hgk : g≠k) :
    blockAt (scaledEvenDot b t h) g k=0 := by
  fin_cases h <;> fin_cases g <;> fin_cases k <;> try contradiction
  all_goals
    simp [scaledEvenDot,Fin.sum_univ_two,block_add,block_smul,
      FirstJetResolvent.fullStar_block,FirstJetResolvent.donor_blockAt]

private theorem odd_dot_block_diag (h g : Fin 2) :
    blockAt (oddDot b t h) g g=0 := by
  fin_cases h <;> fin_cases g <;>
    simp [oddDot,Fin.sum_univ_two,block_add,block_smul,oddIndex,
      FirstJetResolvent.fullStar_block,FirstJetResolvent.donor_blockAt]

def normalizedEven : M8 (K:=L o) :=
  OriginalTotal.shiftFromPhysical p 0*referenceInverse o
def normalizedOdd (h : Fin 2) : M8 (K:=L o) :=
  OriginalTotal.shiftFromPhysical p (oddIndex h)*referenceInverse o
def referenceDotFull (r : L o) : M8 (K:=L o) := r • scaledEvenDot b t 1
def evenDotFull (r : L o) : M8 (K:=L o) :=
  (r • scaledEvenDot b t 0-normalizedEven o*referenceDotFull o r)*referenceInverse o
def oddDotFull (r : L o) (h : Fin 2) : M8 (K:=L o) :=
  (r • oddDot b t h-normalizedOdd o h*referenceDotFull o r)*referenceInverse o

private theorem normalized_even_blocks (g k : Fin 2) :
    blockAt (normalizedEven o) g k=if g=k then evenDiag p else 0 := by
  change blockAt (OriginalTotal.shiftFromPhysical p (evenIndex 0)*referenceInverse o) g k=_
  rw [blockAt_mul]
  simp only [shift_even_blocks,inverse_blocks]
  fin_cases g <;> fin_cases k <;>
    simp [evenDiag,evenWeight,invDiag,Matrix.diagonal_mul_diagonal,div_eq_mul_inv]

private theorem normalized_odd_blocks (h g k : Fin 2) :
    blockAt (normalizedOdd o h) g k=if g=k then 0 else Ndiag p h := by
  unfold normalizedOdd
  rw [blockAt_mul]
  simp only [shift_odd_blocks,inverse_blocks]
  fin_cases g <;> fin_cases k <;>
    simp [Ndiag,normWeight,invDiag,Matrix.diagonal_mul_diagonal,div_eq_mul_inv]

private theorem even_velocity_blocks (r : L o) (g k : Fin 2) :
    blockAt (evenDotFull o r) g k=
      if g=k then r • evenNormDot b t g else 0 := by
  unfold evenDotFull referenceDotFull
  simp only [blockAt_mul,block_sub,block_smul,normalized_even_blocks,inverse_blocks]
  fin_cases g <;> fin_cases k <;>
    simp [even_dot_block_off,evenNormDot,referenceDot,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

private theorem odd_velocity_blocks (r : L o) (h g k : Fin 2) :
    blockAt (oddDotFull o r h) g k=
      if g=k then 0 else r • normalizedDot b t (referenceDot b t) h g := by
  unfold oddDotFull referenceDotFull
  simp only [blockAt_mul,block_sub,block_smul,normalized_odd_blocks,inverse_blocks]
  fin_cases g <;> fin_cases k <;>
    simp [even_dot_block_off,odd_dot_block_diag,normalizedDot,referenceDot,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem normalized_constant_commute (h : Fin 2) :
    Commute (normalizedEven o) (normalizedOdd o h) := by
  show normalizedEven o*normalizedOdd o h=normalizedOdd o h*normalizedEven o
  apply matrix_eq_of_blocks
  intro g k
  simp only [blockAt_mul,normalized_even_blocks,normalized_odd_blocks]
  fin_cases g <;> fin_cases k <;>
    simp [evenDiag,Ndiag,Matrix.diagonal_mul_diagonal,mul_comm]

theorem normalized_cross_derivative (r : L o) (h : Fin 2) :
    normalizedEven o*oddDotFull o r h+evenDotFull o r*normalizedOdd o h=
      normalizedOdd o h*evenDotFull o r+oddDotFull o r h*normalizedEven o := by
  apply matrix_eq_of_blocks
  intro g k
  have hx (g : Fin 2) := sub_eq_sub_iff_add_eq_add.mp
    (GraphPhysicalFirstJet.actual_cross_jet o h g)
  simp only [block_add,blockAt_mul,normalized_even_blocks,normalized_odd_blocks,
    even_velocity_blocks,odd_velocity_blocks]
  fin_cases g <;> fin_cases k
  · simp
  · simpa [smul_add,Matrix.smul_mul,Matrix.mul_smul] using
      congrArg (fun M : M4 (K:=L o) => r • M) (hx 0)
  · simpa [smul_add,Matrix.smul_mul,Matrix.mul_smul] using
      congrArg (fun M : M4 (K:=L o) => r • M) (hx 1)
  · simp

theorem normalized_odd_constant_commute :
    Commute (normalizedOdd o 0) (normalizedOdd o 1) := by
  show normalizedOdd o 0 * normalizedOdd o 1 = normalizedOdd o 1 * normalizedOdd o 0
  apply matrix_eq_of_blocks
  intro g k
  simp only [blockAt_mul, normalized_odd_blocks]
  fin_cases g <;> fin_cases k <;>
    simp [Ndiag, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The full Leibniz derivative of the normalized odd commutator
is the scaled original physical derivative in both parity blocks. -/
theorem normalized_odd_derivative (r : L o) :
    normalizedOdd o 0 * oddDotFull o r 1 + oddDotFull o r 0 * normalizedOdd o 1 =
      normalizedOdd o 1 * oddDotFull o r 0 + oddDotFull o r 1 * normalizedOdd o 0 := by
  have he (g : Fin 2) :
      Ndiag p 0 * normalizedDot b t (referenceDot b t) 1 (1-g) +
        normalizedDot b t (referenceDot b t) 0 g * Ndiag p 1 =
      Ndiag p 1 * normalizedDot b t (referenceDot b t) 0 (1-g) +
        normalizedDot b t (referenceDot b t) 1 g * Ndiag p 0 := by
    apply sub_eq_zero.mp
    calc
      _ = commutatorDotAt b t (referenceDot b t) g := by
        unfold commutatorDotAt
        abel
      _ = 0 := GraphOddFirstJet.actual_odd_derivative o g
  apply matrix_eq_of_blocks
  intro g k
  simp only [block_add, blockAt_mul, normalized_odd_blocks, odd_velocity_blocks]
  fin_cases g <;> fin_cases k
  · simpa [smul_add, Matrix.smul_mul, Matrix.mul_smul] using
      congrArg (fun M : M4 (K:=L o) => r • M) (he 0)
  · simp
  · simp
  · simpa [smul_add, Matrix.smul_mul, Matrix.mul_smul] using
      congrArg (fun M : M4 (K:=L o) => r • M) (he 1)

def referenceInverseJet : Jet8 (L o) :=
  matrixJet (referenceInverse o)
    (-(referenceInverse o*referenceDotFull o (EtaDivisionData.etaDen p)⁻¹*
      referenceInverse o))

private theorem Lrow_unit : (ActualDonorDivision.Lrow b 1).det≠0 := by
  unfold ActualDonorDivision.Lrow
  rw [Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)

theorem vertex_even_jet (h : Fin 2) :
    vertexEven b h=matrixJet (OriginalTotal.shiftFromPhysical p (evenIndex h))
      ((EtaDivisionData.etaDen p)⁻¹ • scaledEvenDot b t h) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact vertexEven_archive b op.graph
    (CubicBalance.donorRefUnit b op.graph.physical op.donor) op.r (Lrow_unit o)
    op.Qunit (GraphAxis.graph_etaDen_nonzero o) op.p0 h

theorem vertex_odd_jet (h : Fin 2) :
    vertexOdd b h=matrixJet (OriginalTotal.shiftFromPhysical p (oddIndex h))
      ((EtaDivisionData.etaDen p)⁻¹ • oddDot b t h) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact vertexOdd_archive b op.graph
    (CubicBalance.donorRefUnit b op.graph.physical op.donor) op.r (Lrow_unit o)
    op.Qunit (GraphAxis.graph_etaDen_nonzero o) h

theorem moving_reference_inverse_pair :
    vertexEven b 1*referenceInverseJet o=1 ∧
      referenceInverseJet o*vertexEven b 1=1 := by
  rw [vertex_even_jet]
  constructor
  · exact ModularRegularAt.matrixJet_inverse_right _ _ _ (reference_inverse_pair o).1
  · exact ModularRegularAt.matrixJet_inverse_left _ _ _ (reference_inverse_pair o).2

private theorem normalized_jet (A V : M8 (K:=L o)) :
    matrixJet A V*referenceInverseJet o=
      matrixJet (A*referenceInverse o)
        ((V-(A*referenceInverse o)*referenceDotFull o (EtaDivisionData.etaDen p)⁻¹)*
          referenceInverse o) := by
  unfold referenceInverseJet
  rw [matrixJet_mul]
  congr 1
  noncomm_ring

/-- Actual dual-number cross commutation in the frozen vertex frame,
normalized by the moving even reference. -/
theorem vertex_cross_commute (h : Fin 2) :
    Commute (vertexEven b 0*referenceInverseJet o)
      (vertexOdd b h*referenceInverseJet o) := by
  rw [vertex_even_jet,vertex_odd_jet,normalized_jet,normalized_jet]
  change Commute
    (matrixJet (normalizedEven o) (evenDotFull o (EtaDivisionData.etaDen p)⁻¹))
    (matrixJet (normalizedOdd o h) (oddDotFull o (EtaDivisionData.etaDen p)⁻¹ h))
  show _*_=_*_
  rw [matrixJet_mul,matrixJet_mul,(normalized_constant_commute o h).eq,
    normalized_cross_derivative o]

/-- Actual dual-number commutation of the two original odd vertex
jets, normalized by the same moving even reference. -/
theorem vertex_odd_commute :
    Commute (vertexOdd b 0 * referenceInverseJet o)
      (vertexOdd b 1 * referenceInverseJet o) := by
  rw [vertex_odd_jet, vertex_odd_jet, normalized_jet, normalized_jet]
  change Commute
    (matrixJet (normalizedOdd o 0) (oddDotFull o (EtaDivisionData.etaDen p)⁻¹ 0))
    (matrixJet (normalizedOdd o 1) (oddDotFull o (EtaDivisionData.etaDen p)⁻¹ 1))
  show _ * _ = _ * _
  rw [matrixJet_mul, matrixJet_mul, (normalized_odd_constant_commute o).eq,
    normalized_odd_derivative o]

end
end Brent.Paper2.Nonlinear.Receiving.GraphNormalizedVertexJets
