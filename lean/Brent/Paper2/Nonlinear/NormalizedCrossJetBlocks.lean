import Brent.Paper2.Nonlinear.GraphPhysicalFirstJet
import Brent.Paper2.Nonlinear.DiagonalClosureVertex

/-! The archived cross derivative determines the full normalized dual
matrix equation. The reference derivative is retained in the explicit
inverse jet, and the common archive scale is applied to all velocities. -/
namespace Brent.Paper2.Nonlinear.Receiving.NormalizedCrossJetBlocks
open PhysicalSource CubicBalance FirstJetPath FirstJetNormalizedDiagonal
open FirstJetCrossPhysical DiagonalClosure
open GraphClosure (physicalOddReceivingJet)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenSlice (b : GraphBase K) (t k : K) (h g : Fin 2) :=
  dj (Matrix.diagonal (E b.physical (FirstJetTrace.evenIndex h)))
    (k • blockAt (FirstJetTrace.scaledEvenDot b t h) g g)

def oddSlice (b : GraphBase K) (t k : K) (h g : Fin 2) :=
  dj (Matrix.diagonal (E b.physical (ActualNumerators.oddIndex h)))
    (k • blockAt (oddDot b t h) g (1-g))

def referenceInverse (b : GraphBase K) (t k : K) (g : Fin 2) :=
  dj (invDiag b.physical)
    (-(invDiag b.physical*(k • referenceDot b t g)*invDiag b.physical))

private theorem scaled_quotient (A D I R : M4 (K:=K)) (k : K) :
    dj A (k • D)*dj I (-(I*(k • R)*I))=
      dj (A*I) (k • ((D-A*I*R)*I)) := by
  rw [dj_mul]
  congr 1
  calc
    _ = k • (-(A*(I*R*I))+D*I) := by
      simp only [Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul,
        smul_add,smul_neg]
    _ = _ := by congr 1; noncomm_ring

private theorem diagonal_quotient (p : Base K) (a : Fin 4 → K) :
    Matrix.diagonal a*invDiag p=
      Matrix.diagonal (fun i => a i/E p 1 i) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [invDiag,Matrix.diagonal_mul,Matrix.diagonal_apply,div_eq_mul_inv]
  · simp [invDiag,Matrix.diagonal_mul,Matrix.diagonal_apply,hij,div_eq_mul_inv]

theorem even_normalized (b : GraphBase K) (t k : K) (g : Fin 2) :
    evenSlice b t k 0 g*referenceInverse b t k g=
      dj (evenDiag b.physical) (k • evenNormDot b t g) := by
  rw [evenSlice,referenceInverse,scaled_quotient,diagonal_quotient]
  rfl

theorem odd_normalized (b : GraphBase K) (t k : K) (h g : Fin 2) :
    oddSlice b t k h g*referenceInverse b t k (1-g)=
      dj (Ndiag b.physical h) (k • normalizedDot b t (referenceDot b t) h g) := by
  rw [oddSlice,referenceInverse,scaled_quotient,diagonal_quotient]
  fin_cases h <;> rfl

theorem reference_inverse_left (b : GraphBase K) (t k : K) (g : Fin 2)
    (he : ∀ i, E b.physical 1 i≠0) :
    referenceInverse b t k g*evenSlice b t k 1 g=1 := by
  have hi : invDiag b.physical*Matrix.diagonal (E b.physical 1)=1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [invDiag,Matrix.diagonal_mul,Matrix.diagonal_apply,he]
    · simp [invDiag,Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.one_apply,hij]
  change dj (invDiag b.physical)
      (-(invDiag b.physical*(k • referenceDot b t g)*invDiag b.physical))*
    dj (Matrix.diagonal (E b.physical 1)) (k • referenceDot b t g)=1
  rw [dj_mul,hi]
  have hz : invDiag b.physical*(k • referenceDot b t g)+
      (-(invDiag b.physical*(k • referenceDot b t g)*invDiag b.physical))*
        Matrix.diagonal (E b.physical 1)=0 := by
    rw [Matrix.neg_mul,mul_assoc (invDiag b.physical*(k • referenceDot b t g)),
      hi,mul_one,add_neg_cancel]
  rw [hz]
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;> simp [dj,Matrix.one_apply,hij]

theorem reference_inverse_right (b : GraphBase K) (t k : K) (g : Fin 2)
    (he : ∀ i, E b.physical 1 i≠0) :
    evenSlice b t k 1 g*referenceInverse b t k g=1 := by
  have hi : Matrix.diagonal (E b.physical 1)*invDiag b.physical=1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [invDiag,Matrix.diagonal_mul,Matrix.diagonal_apply,he]
    · simp [invDiag,Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.one_apply,hij]
  change dj (Matrix.diagonal (E b.physical 1)) (k • referenceDot b t g)*
    dj (invDiag b.physical)
      (-(invDiag b.physical*(k • referenceDot b t g)*invDiag b.physical))=1
  rw [dj_mul,hi]
  have hz : Matrix.diagonal (E b.physical 1)*
      (-(invDiag b.physical*(k • referenceDot b t g)*invDiag b.physical))+
      (k • referenceDot b t g)*invDiag b.physical=0 := by
    rw [Matrix.mul_neg,← mul_assoc,← mul_assoc,hi,one_mul,neg_add_cancel]
  rw [hz]
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;> simp [dj,Matrix.one_apply,hij]

/-- The four linearized cross equations give the complete dual
intertwining equation, including both parity velocities. -/
theorem normalized_cross (b : GraphBase K) (t k : K)
    (hx : CrossJet b t (referenceDot b t) (evenNormDot b t)) (h g : Fin 2) :
    (evenSlice b t k 0 g*referenceInverse b t k g)*
      (oddSlice b t k h g*referenceInverse b t k (1-g))=
    (oddSlice b t k h g*referenceInverse b t k (1-g))*
      (evenSlice b t k 0 (1-g)*referenceInverse b t k (1-g)) := by
  rw [even_normalized,odd_normalized,even_normalized,dj_mul,dj_mul]
  apply congrArg₂ dj
  · exact (diagonal_commutes (evenWeight b.physical) (normWeight b.physical h)).eq
  · simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_add]
    exact congrArg (fun M : M4 (K:=K) => k • M)
      (sub_eq_sub_iff_add_eq_add.mp (hx h g))

private theorem shifted_block_even (b : GraphBase K) (h g : Fin 2) :
    blockAt (OriginalTotal.shiftFromPhysical b.physical (FirstJetTrace.evenIndex h)) g g=
      Matrix.diagonal (E b.physical (FirstJetTrace.evenIndex h)) := by
  ext i j
  fin_cases h <;> fin_cases g <;> fin_cases i <;> fin_cases j <;>
    simp [blockAt,OriginalTotal.shiftFromPhysical,graded,diag,
      FirstJetTrace.evenIndex,ActualDonorCompatibility.E_flip,Fin.ofNat,
      Matrix.diagonal_apply]

private theorem shifted_block_odd (b : GraphBase K) (h g : Fin 2) :
    blockAt (OriginalTotal.shiftFromPhysical b.physical (ActualNumerators.oddIndex h))
      g (1-g)=Matrix.diagonal (E b.physical (ActualNumerators.oddIndex h)) := by
  ext i j
  fin_cases h <;> fin_cases g <;> fin_cases i <;> fin_cases j <;>
    simp [blockAt,OriginalTotal.shiftFromPhysical,graded,diag,
      ActualNumerators.oddIndex,ActualDonorCompatibility.E_flip,Fin.ofNat,
      Matrix.diagonal_apply]

theorem vertex_even_block (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hQ : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (h0 : p0 b≠0) (h g : Fin 2) :
    CrossProjectorBinding.blockAt8 (vertexEven b h) g g=
      evenSlice b (PhysicalReference.rulingRatio b)
        (EtaDivisionData.etaDen b.physical)⁻¹ h g := by
  rw [vertexEven_archive b u hd hr hl hQ he h0 h]
  change dj (blockAt (OriginalTotal.shiftFromPhysical b.physical
      (FirstJetTrace.evenIndex h)) g g)
    ((EtaDivisionData.etaDen b.physical)⁻¹ •
      blockAt (FirstJetTrace.scaledEvenDot b (PhysicalReference.rulingRatio b) h) g g)=_
  rw [shifted_block_even]
  rfl

theorem vertex_odd_block (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hQ : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (h g : Fin 2) :
    CrossProjectorBinding.blockAt8 (vertexOdd b h) g (1-g)=
      oddSlice b (PhysicalReference.rulingRatio b)
        (EtaDivisionData.etaDen b.physical)⁻¹ h g := by
  rw [vertexOdd_archive b u hd hr hl hQ he h]
  change dj (blockAt (OriginalTotal.shiftFromPhysical b.physical
      (ActualNumerators.oddIndex h)) g (1-g))
    ((EtaDivisionData.etaDen b.physical)⁻¹ •
      blockAt (oddDot b (PhysicalReference.rulingRatio b) h) g (1-g))=_
  rw [shifted_block_odd]
  rfl

section Actual
open RankGraph GraphRankLocal (L) GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Actual full normalized block equation on the selected graph field.
No mixed, diagonal, archive-axis, or commutator premise is supplied. -/
theorem actual_normalized_cross (k : L o) (h g : Fin 2) :
    let b := physicalBase o
    let t := PhysicalReference.rulingRatio b
    (evenSlice b t k 0 g*referenceInverse b t k g)*
      (oddSlice b t k h g*referenceInverse b t k (1-g))=
    (oddSlice b t k h g*referenceInverse b t k (1-g))*
      (evenSlice b t k 0 (1-g)*referenceInverse b t k (1-g)) :=
  normalized_cross _ _ k (GraphPhysicalFirstJet.actual_cross_jet o) h g

end Actual
end
end Brent.Paper2.Nonlinear.Receiving.NormalizedCrossJetBlocks
