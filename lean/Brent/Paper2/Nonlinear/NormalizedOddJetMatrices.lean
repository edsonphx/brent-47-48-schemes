import Brent.Paper2.Nonlinear.NormalizedCrossJetMatrices

/-! Commutation of the two original odd vertex jets after division by
the moving even reference. Exact physical first-jet identities and the
linearized cross equations give every entry of the odd commutator.
The residue mark is used only to certify simple spectrum. -/
namespace Brent.Paper2.Nonlinear.Receiving.NormalizedOddJetMatrices
open PhysicalSource CubicBalance FirstJetPath FirstJetNormalizedDiagonal
open FirstJetCrossPhysical DiagonalClosure NormalizedCrossJetBlocks
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def normalizedOddBlock (b : GraphBase K) (t k : K) (h g : Fin 2) :=
  oddSlice b t k h g*NormalizedCrossJetBlocks.referenceInverse b t k (1-g)

/-- Retain both velocities of the normalizer in the dual product.
Vanishing is obtained from the complete odd commutator derivative. -/
theorem normalized_odd_block (b : GraphBase K) (t k : K)
    (hodd : ∀ g, commutatorDotAt b t (referenceDot b t) g=0) (g : Fin 2) :
    normalizedOddBlock b t k 0 g*normalizedOddBlock b t k 1 (1-g)=
      normalizedOddBlock b t k 1 g*normalizedOddBlock b t k 0 (1-g) := by
  unfold normalizedOddBlock
  rw [odd_normalized,odd_normalized,odd_normalized,odd_normalized,dj_mul,dj_mul]
  apply congrArg₂ dj
  · exact (diagonal_commutes (normWeight b.physical 0) (normWeight b.physical 1)).eq
  · simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_add]
    have hd :
        normalizedDot b t (referenceDot b t) 0 g*Ndiag b.physical 1+
          Ndiag b.physical 0*normalizedDot b t (referenceDot b t) 1 (1-g)=
        normalizedDot b t (referenceDot b t) 1 g*Ndiag b.physical 0+
          Ndiag b.physical 1*normalizedDot b t (referenceDot b t) 0 (1-g) := by
      apply sub_eq_zero.mp
      simpa only [commutatorDotAt,sub_sub] using hodd g
    exact congrArg (fun M : M4 (K:=K) => k • M) (by
      simpa only [add_comm] using hd)

theorem normalized_odd (b : GraphBase K) (t k : K)
    (hodd : ∀ g, commutatorDotAt b t (referenceDot b t) g=0) :
    Commute
      (NormalizedCrossJetMatrices.oddJet b t k 0*
        NormalizedCrossJetMatrices.referenceInverse b t k)
      (NormalizedCrossJetMatrices.oddJet b t k 1*
        NormalizedCrossJetMatrices.referenceInverse b t k) := by
  simp only [NormalizedCrossJetMatrices.oddJet,
    NormalizedCrossJetMatrices.referenceInverse,
    ParityBlockAssembly.offDiagonal_diagonal]
  exact ParityBlockAssembly.commute_odd_of_products _ _
    (normalized_odd_block b t k hodd)

section Actual
open RankSource RankPhysical ModularRegularAt RankGraph GraphRankLocal
open GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (GraphRankLocal.L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The four residue weights are pairwise distinct. This finite
calculation supplies nonvanishing only, never generic vanishing. -/
theorem anchor_even_spectrum :
    Function.Injective (evenWeight RankSource.anchor.physical) := by
  decide +kernel

theorem evenWeight_regular (i : Fin 4) :
    At (RankSource.ctx o) (evenWeight RankSource.base.physical i)
      (evenWeight RankSource.anchor.physical i) := by
  unfold evenWeight
  exact ModularRegularAt.div (RankSource.ctx o)
    (RankPhysical.physical_regular o 0 0 i i).2
    (RankPhysical.physical_regular o 0 1 i i).2 (by fin_cases i <;> decide +kernel)

theorem evenWeight_map {F G : Type*} [Field F] [Field G]
    (f : F →+* G) (p : PhysicalSource.Base F) (i : Fin 4) :
    evenWeight (GraphRankPhysical.mapPhysical f p) i=f (evenWeight p i) := by
  fin_cases i <;>
    simp [evenWeight,PhysicalSource.E,PhysicalSource.Eraw,
      PhysicalSource.G,PhysicalSource.G0,PhysicalSource.f,PhysicalSource.W,
      PhysicalSource.L,GraphRankPhysical.mapPhysical,map_div₀]

theorem actual_even_spectrum :
    Function.Injective (evenWeight (physicalBase o).physical) := by
  intro i j hij
  by_contra hne
  have hn := OrderedCoverPhysicalUnits.generic_ne
    (ModularRegularAt.sub (RankSource.ctx o) (evenWeight_regular o i)
      (evenWeight_regular o j))
    (sub_ne_zero.mpr (fun h => hne (anchor_even_spectrum h)))
  have hm := GraphAxis.mapped_ne (baseFieldMap o) _ hn
  apply hm
  rw [map_sub]
  have hi : evenWeight (physicalBase o).physical i=
      baseFieldMap o (evenWeight RankSource.base.physical i) := by
    rw [physicalBase,GraphRankPhysical.physical_map,evenWeight_map]
  have hj : evenWeight (physicalBase o).physical j=
      baseFieldMap o (evenWeight RankSource.base.physical j) := by
    rw [physicalBase,GraphRankPhysical.physical_map,evenWeight_map]
  rw [← hi,← hj,hij,sub_self]

/-- Every entry of the original normalized odd derivative vanishes
over the selected characteristic-zero graph field. -/
theorem actual_full_odd_derivative (g : Fin 2) :
    commutatorDotAt (physicalBase o)
      (PhysicalReference.rulingRatio (physicalBase o))
      (referenceDot (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))) g=0 := by
  apply full_odd_derivative _ _ _
    (evenNormDot (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o)))
    (GraphPhysicalFirstJet.actual_cross_jet o) (actual_even_spectrum o)
  intro i
  rw [commutator_diagonal_binding,GraphPhysicalFirstJet.actual_first_jet o i,zero_mul]

/-- The full odd vertex operators commute after normalization by
the actual moving reference; no compatibility premise remains. -/
theorem actual_normalized_odd :
    Commute
      (vertexOdd (physicalBase o) 0*NormalizedCrossJetMatrices.actualReferenceInverse o)
      (vertexOdd (physicalBase o) 1*NormalizedCrossJetMatrices.actualReferenceInverse o) := by
  rw [NormalizedCrossJetMatrices.actual_vertex_odd,
    NormalizedCrossJetMatrices.actual_vertex_odd]
  exact normalized_odd _ _ _ (actual_full_odd_derivative o)

end Actual
end
end Brent.Paper2.Nonlinear.Receiving.NormalizedOddJetMatrices
