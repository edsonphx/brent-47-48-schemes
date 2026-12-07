import Brent.Paper2.Orbit
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! BINARY_SCHEME: lift the already checked rank and orbit machinery to any field
extension of F2. No new large elimination trace is needed. -/
namespace Brent.Paper2.BinaryScheme

open Brent.Paper2.Orbit
open scoped BigOperators

theorem binary_regular (p : BinaryPoint) : IsRegularLocalRing (BinaryLocalRing p) := by
  apply pointLocalRing_regular (binary p) (binary_solves p)
  rw [variable_count_47, binary_jacobian_rank]
  exact binary_localDimension_ge_139 p

/-- Rank is unchanged under an injective field map, by the same minor
characterization already used in the DPS48 development. -/
theorem rank_map_field {k K m n : Type*} [Field k] [Field K]
    [Fintype m] [Fintype n] [DecidableEq n]
    (f : k →+* K) (A : Matrix m n k) : (A.map f).rank = A.rank := by
  classical
  apply le_antisymm
  · apply (Census.Minors.rank_le_iff_minors (A.map f) A.rank).mpr
    intro i j
    change ((A.submatrix i j).map f).det = 0
    rw [← f.map_det, Census.Minors.det_submatrix_eq_zero A i j (by omega), map_zero]
  · by_contra h
    obtain ⟨i,j,hij⟩ := Census.Minors.exists_minor_ne_zero A
      (n := (A.map f).rank + 1) (by omega)
    have hz := Census.Minors.det_submatrix_eq_zero (A.map f) i j (by omega)
    change ((A.submatrix i j).map f).det = 0 at hz
    rw [← f.map_det, map_eq_zero_iff f f.injective] at hz
    exact hij hz

section FieldExtension
variable {K : Type*} [Field K] (f : ZMod 2 →+* K)

def binaryOver (p : BinaryPoint) : Decomposition K Vertex Term47 :=
  (binary p).map f

theorem binaryOver_solves (p : BinaryPoint) : (binaryOver f p).Solves :=
  Decomposition.solves_map f (binary_solves p)

theorem binaryOver_jacobian_rank (p : BinaryPoint) :
    Module.finrank K (Submodule.span K (Set.range
      (fun x : Variable Vertex Term47 => fun e : EquationIndex Vertex =>
        (binaryOver f p).jacobianColumn x e.1 e.2.1 e.2.2))) = 2117 := by
  let J : Matrix (Variable Vertex Term47) (EquationIndex Vertex) (ZMod 2) :=
    fun x e => (binary p).jacobianColumn x e.1 e.2.1 e.2.2
  have hJ : J.rank = 2117 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact binary_jacobian_rank p
  have hmap : (J.map f).row = (fun x : Variable Vertex Term47 =>
      fun e : EquationIndex Vertex =>
        (binaryOver f p).jacobianColumn x e.1 e.2.1 e.2.2) := by
    funext x e
    exact (Decomposition.jacobianColumn_map f (binary p) x e.1 e.2.1 e.2.2).symm
  rw [← hmap, ← Matrix.rank_eq_finrank_span_row, rank_map_field f J, hJ]

theorem binaryOver_orbit_rank (p : BinaryPoint) :
    Module.finrank K (Submodule.span K (Set.range (coefficient (binaryOver f p)))) =
      139 := by
  let O : Matrix (Generator 47) (Variable Vertex Term47) (ZMod 2) :=
    fun g x => coefficient (binary p) g x
  have hO : O.rank = 139 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact orbit_rank p
  have hmap : (O.map f).row = coefficient (binaryOver f p) := by
    funext g x
    exact (coefficient_map f (binary p) g x).symm
  rw [← hmap, ← Matrix.rank_eq_finrank_span_row, rank_map_field f O, hO]

theorem binaryOver_dimension (p : BinaryPoint) :
    ringKrullDim (PointLocalRing (binaryOver f p) (binaryOver_solves f p)) = 139 := by
  apply le_antisymm
  · simpa [variable_count_47, binaryOver_jacobian_rank f p] using
      pointLocalDimension_le (binaryOver f p) (binaryOver_solves f p)
  · obtain ⟨dir, hdir⟩ := Census.Minors.exists_independent_subfamily
      (coefficient (binaryOver f p)) (n := 139) (by rw [binaryOver_orbit_rank f p])
    exact lower_of_directions (binaryOver f p) dir (binaryOver_solves f p) hdir

theorem binaryOver_regular (p : BinaryPoint) :
    IsRegularLocalRing (PointLocalRing (binaryOver f p) (binaryOver_solves f p)) := by
  apply pointLocalRing_regular (binaryOver f p) (binaryOver_solves f p)
  rw [variable_count_47, binaryOver_jacobian_rank f p, binaryOver_dimension f p]
  decide

end FieldExtension

/-- Exact equivalence between the existing augmented-image obstruction and
a normalized dual cokernel functional. This does not identify the functional
with the particular support printed in Appendix A. -/
theorem obstruction_iff_functional (p : BinaryPoint) :
    obstruction p ∉ jacobianImage p ↔
      ∃ ell : (EquationIndex Vertex → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        (∀ x : Variable Vertex Term47,
          ell (fun e => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) = 0) ∧
        ell (obstruction p) = 1 := by
  constructor
  · intro h
    obtain ⟨ell, hn, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    refine ⟨ell, ?_, ?_⟩
    · intro x
      have hx : (fun e : EquationIndex Vertex =>
          (binary p).jacobianColumn x e.1 e.2.1 e.2.2) ∈ jacobianImage p :=
        Submodule.subset_span ⟨x,rfl⟩
      have he := Submodule.mem_map_of_mem ell hx
      rw [hm] at he
      exact Submodule.mem_bot.mp he
    · rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide)
        (ell (obstruction p)) with h0 | h1
      · exact (hn h0).elim
      · exact h1
  · rintro ⟨ell, hJ, hF⟩ h
    have hk : jacobianImage p ≤ LinearMap.ker ell := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact hJ x
    have hz : ell (obstruction p) = 0 := hk h
    rw [hF] at hz
    exact one_ne_zero hz

theorem binary_cokernel_functional (p : BinaryPoint) :
    ∃ ell : (EquationIndex Vertex → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ x : Variable Vertex Term47,
        ell (fun e => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) = 0) ∧
      ell (obstruction p) = 1 :=
  (obstruction_iff_functional p).mp (residual_not_in_image p)

end Brent.Paper2.BinaryScheme
