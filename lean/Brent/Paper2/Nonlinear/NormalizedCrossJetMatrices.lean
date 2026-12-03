import Brent.Paper2.Nonlinear.NormalizedCrossJetBlocks
import Brent.Paper2.Nonlinear.ParityBlockAssembly
import Brent.Paper2.Nonlinear.DerivativeRepair

/-! The full physical vertex jets satisfy the normalized cross equations.
Both parity blocks and the moving common normalizer are assembled over
the dual ring. No inverse of a dual matrix is defined by field notation. -/
namespace Brent.Paper2.Nonlinear.Receiving.NormalizedCrossJetMatrices
open PhysicalSource CubicBalance FirstJetPath DiagonalClosure GraphClosure
open NormalizedCrossJetBlocks
open CrossProjectorBinding (Even8 even8_mul)
open JetSpectral DerivativeRepair
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenJet (b : GraphBase K) (t k : K) (h : Fin 2) : Jet8 K :=
  ParityBlockAssembly.diagonal (evenSlice b t k h)

def oddJet (b : GraphBase K) (t k : K) (h : Fin 2) : Jet8 K :=
  ParityBlockAssembly.offDiagonal (oddSlice b t k h)

def referenceInverse (b : GraphBase K) (t k : K) : Jet8 K :=
  ParityBlockAssembly.diagonal (NormalizedCrossJetBlocks.referenceInverse b t k)

theorem inverse_left (b : GraphBase K) (t k : K)
    (he : ∀ i, E b.physical 1 i≠0) :
    referenceInverse b t k*evenJet b t k 1=1 := by
  rw [referenceInverse,evenJet,ParityBlockAssembly.diagonal_mul]
  simp only [NormalizedCrossJetBlocks.reference_inverse_left b t k _ he]
  exact ParityBlockAssembly.diagonal_one

theorem inverse_right (b : GraphBase K) (t k : K)
    (he : ∀ i, E b.physical 1 i≠0) :
    evenJet b t k 1*referenceInverse b t k=1 := by
  rw [referenceInverse,evenJet,ParityBlockAssembly.diagonal_mul]
  simp only [NormalizedCrossJetBlocks.reference_inverse_right b t k _ he]
  exact ParityBlockAssembly.diagonal_one

theorem normalized_cross (b : GraphBase K) (t k : K)
    (hx : FirstJetNormalizedDiagonal.CrossJet b t
      (FirstJetCrossPhysical.referenceDot b t) (FirstJetCrossPhysical.evenNormDot b t))
    (h : Fin 2) :
    Commute (evenJet b t k 0*referenceInverse b t k)
      (oddJet b t k h*referenceInverse b t k) := by
  rw [evenJet,oddJet,referenceInverse,ParityBlockAssembly.diagonal_mul,
    ParityBlockAssembly.offDiagonal_diagonal]
  exact ParityBlockAssembly.commute_of_intertwining _ _
    (NormalizedCrossJetBlocks.normalized_cross b t k hx h)

private theorem off_block_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin 8) (Fin 8) R) (ha : CrossProjectorBinding.Even8 A)
    (g k : Fin 2) (hgk : g≠k) : ParityBlockAssembly.extract A g k=0 := by
  apply Matrix.ext
  intro i j
  apply ha
  fin_cases g <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num at hgk ⊢

private theorem diagonal_block_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin 8) (Fin 8) R) (ha : DerivativeRepair.OddSupport A)
    (g : Fin 2) : ParityBlockAssembly.extract A g g=0 := by
  apply Matrix.ext
  intro i j
  apply ha
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

theorem vertexEven_even (b : GraphBase K)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0) (h : Fin 2) :
    Even8 (vertexEven b h) := by
  have hL := epsL_even b (PhysicalReference.rulingRatio b) hd hQ
  have hD0 := dj_even (D b.physical 0) 0 (donor_even _ _ (by decide)) even_zero_field
  have hD1 := dj_even (D b.physical 1) 0 (donor_even _ _ (by decide)) even_zero_field
  have hR0 := dj_even (R b.physical 0) 0 (receiver_even _ _ (by decide)) even_zero_field
  have hR1 := dj_even (R b.physical 1) 0 (receiver_even _ _ (by decide)) even_zero_field
  have h0 : Even8 (evenZero b) :=
    even_add_jet hR0 (even8_mul hL (even_smul_jet _ hD1))
  have h1 : Even8 (evenOne b) :=
    even_add_jet hR1 (even8_mul hL (even_smul_jet _ hD0))
  exact even_add_jet (even_smul_jet _ h0) (even_smul_jet _ h1)

theorem physicalOdd_odd (b : GraphBase K)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0) (h : Fin 2) :
    OddSupport (physicalOddReceivingJet b h) := by
  have hL := epsL_even b (PhysicalReference.rulingRatio b) hd hQ
  have hR := dj_odd (R b.physical (ActualNumerators.oddIndex h))
    (PhysicalParityTransport.receiver_odd _ _ (by fin_cases h <;> decide))
  have hD0 := dj_odd (D b.physical 2) (PhysicalParityTransport.donor_odd _ _ (by decide))
  have hD1 := dj_odd (D b.physical 3) (PhysicalParityTransport.donor_odd _ _ (by decide))
  have hM : OddSupport (oddPairJet b
      (dj (even0 b) (normOdd1 b (slope b (PhysicalReference.rulingRatio b)))) h) :=
    odd_add (odd_smul _ hD0) (odd_smul _ hD1)
  rw [oddPairJet_dj] at hM
  rw [← physicalOddReceivingJet_expression]
  exact odd_add hR (even_odd hL hM)

theorem vertexOdd_odd (b : GraphBase K)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0) (h : Fin 2) :
    OddSupport (vertexOdd b h) :=
  odd_add (odd_smul _ (physicalOdd_odd b hd hQ 0))
    (odd_smul _ (physicalOdd_odd b hd hQ 1))

theorem vertex_even_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hQ : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (h0 : p0 b≠0) (h : Fin 2) :
    vertexEven b h=evenJet b (PhysicalReference.rulingRatio b)
      (EtaDivisionData.etaDen b.physical)⁻¹ h := by
  apply ParityBlockAssembly.ext_blocks
  intro g k
  rw [evenJet,ParityBlockAssembly.diagonal,ParityBlockAssembly.extract_assemble]
  by_cases hgk : g=k
  · subst k
    rw [if_pos rfl]
    exact vertex_even_block b u hd hr hl hQ he h0 h g
  · rw [if_neg hgk]
    exact off_block_zero _ (vertexEven_even b hd hQ h) g k hgk

theorem vertex_odd_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hQ : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (h : Fin 2) :
    vertexOdd b h=oddJet b (PhysicalReference.rulingRatio b)
      (EtaDivisionData.etaDen b.physical)⁻¹ h := by
  apply ParityBlockAssembly.ext_blocks
  intro g k
  rw [oddJet,ParityBlockAssembly.offDiagonal,ParityBlockAssembly.extract_assemble]
  by_cases hgk : g=k
  · subst k
    rw [if_pos rfl]
    exact diagonal_block_zero _ (vertexOdd_odd b hd hQ h) g
  · rw [if_neg hgk]
    have hk : k=1-g := by fin_cases g <;> fin_cases k <;> norm_num at hgk ⊢
    subst k
    exact vertex_odd_block b u hd hr hl hQ he h g

section Actual
open RankGraph GraphRankLocal (L) GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

private theorem graph_gram_nonzero :
    (ActualDonorDivision.Lrow (physicalBase o) 1).det≠0 := by
  simp only [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)

theorem actual_vertex_even (h : Fin 2) :
    vertexEven (physicalBase o) h=evenJet (physicalBase o)
      (PhysicalReference.rulingRatio (physicalBase o))
      (EtaDivisionData.etaDen (physicalBase o).physical)⁻¹ h :=
  vertex_even_binding _ (GraphAxis.physical_graph_open o)
    (GraphAxis.physical_graph_donor o) (GraphPhysicalFirstJet.r_nonzero o)
    (graph_gram_nonzero o) (GraphAxis.physical_graph_Q o)
    (GraphAxis.graph_etaDen_nonzero o)
    (GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹).p0 h

theorem actual_vertex_odd (h : Fin 2) :
    vertexOdd (physicalBase o) h=oddJet (physicalBase o)
      (PhysicalReference.rulingRatio (physicalBase o))
      (EtaDivisionData.etaDen (physicalBase o).physical)⁻¹ h :=
  vertex_odd_binding _ (GraphAxis.physical_graph_open o)
    (GraphAxis.physical_graph_donor o) (GraphPhysicalFirstJet.r_nonzero o)
    (graph_gram_nonzero o) (GraphAxis.physical_graph_Q o)
    (GraphAxis.graph_etaDen_nonzero o) h

def actualReferenceInverse : Jet8 (L o) :=
  referenceInverse (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
    (EtaDivisionData.etaDen (physicalBase o).physical)⁻¹

theorem actual_inverse_left :
    actualReferenceInverse o*vertexEven (physicalBase o) 1=1 := by
  rw [actual_vertex_even]
  exact inverse_left _ _ _ (GraphPhysicalFirstJet.E1_nonzero o)

theorem actual_inverse_right :
    vertexEven (physicalBase o) 1*actualReferenceInverse o=1 := by
  rw [actual_vertex_even]
  exact inverse_right _ _ _ (GraphPhysicalFirstJet.E1_nonzero o)

/-- Unconditional commutation of the full normalized physical vertex
jets, with the exact moving normalizing reference. -/
theorem actual_normalized_cross (h : Fin 2) :
    Commute (vertexEven (physicalBase o) 0*actualReferenceInverse o)
      (vertexOdd (physicalBase o) h*actualReferenceInverse o) := by
  rw [actual_vertex_even,actual_vertex_odd]
  exact normalized_cross _ _ _ (GraphPhysicalFirstJet.actual_cross_jet o) h

end Actual
end
end Brent.Paper2.Nonlinear.Receiving.NormalizedCrossJetMatrices
