import Brent.MatrixEntryWedgeContraction
import Brent.Paper2.Nonlinear.SourceTangentBoundaryWedge
import Brent.Paper2.Nonlinear.SourceTangentWeightedBinding
import Brent.Paper2.Nonlinear.SourceTangentWeightedSymmetry
import Brent.Paper2.Nonlinear.SourceTangentZeroContractions
import Brent.Paper2.Nonlinear.SourceTangentInfinityContractions

/-! The two original physical odd brackets are exact contractions of
the normalized nine-entry wedge. The receiver and source matrices are
unchanged, and eta is retained without a nonvanishing assumption. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection SourceTangentBoundaryWedge
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem adj_smul (c : K) (M : M4 (K := K)) :
    adj (c • M) = c • adj M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, PfaffianAdjugate.adj, PfaffianAdjugate.star,
      SkewProduct.skew, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem bracket_contraction (b : Base K) (u : UnitOpen b)
    (hx : xN b ≠ 0) (h : Fin 4) :
    (receiver b 2*(adj (weighted (flip b))*row (flip b) h)*receiver (flip b) 3-
      receiver b 3*(adj (weighted (flip b))*row (flip b) h)*receiver (flip b) 2) 0 0 =
      weightedScalar b*
        (∑ i : Fin 4, ∑ j : Fin 4,
          wedgeValue b i j*receiver (flip b) h i j) := by
  have ha : adj (weighted (flip b)) = weightedScalar b • seedAdj b := by
    rw [weighted_binding (flip b) u.flip hx, sparseWeighted, adj_smul,
      weightedScalar_flip]
    rfl
  rw [ha]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Matrix.smul_apply, smul_eq_mul]
  apply congrArg (fun x : K => weightedScalar b*x)
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        ((omega (flip b)*receiver (flip b) 3) i 0*
            (receiver b 2*seedAdj b) 0 j-
          (omega (flip b)*receiver (flip b) 2) i 0*
            (receiver b 3*seedAdj b) 0 j)*receiver (flip b) h i j := by
      simpa only [row, mul_assoc] using
        (Brent.MatrixEntryWedgeContraction.entry
          (receiver b 2*seedAdj b) (omega (flip b)*receiver (flip b) 3)
          (receiver b 3*seedAdj b) (omega (flip b)*receiver (flip b) 2)
          (receiver (flip b) h))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [source_wedge b u]

theorem receiving_zero_contraction (b : Base K) (u : UnitOpen b) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      wedgeValue b i j*receiver (flip b) 0 i j) = bracketCoreValue b := by
  have he : receiver (flip b) 0 =
      H (flip b) 1-Matrix.diagonal (Eprime (flip b) 1) := by
    ext i j
    simp [receiver, pair, PhysicalSource.diag, Matrix.diagonal,
      Matrix.smul_apply, smul_eq_mul]
  rw [he, Brent.MatrixEntryWedgeContraction.subtract_diagonal,
    h1_contraction b u, diagonal1_contraction b u]
  unfold bracketCoreValue bracketGraph h1ContractionValue zeroBracketScale
  field_simp [u.T, u.z, u.z1, u.wz, u.G]
  ring

/-- Complete original constant-reference bracket formula. -/
theorem bracket00_binding (b : Base K) (u : UnitOpen b) (hx : xN b ≠ 0) :
    bracket00 b = weightedScalar b*bracketCoreValue b := by
  have h := bracket_contraction b u hx 0
  rw [receiving_zero_contraction b u] at h
  exact h

theorem receiving_infinity_contraction (b : Base K) (u : UnitOpen b) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      wedgeValue b i j*receiver (flip b) 1 i j) =
        b.A⁻¹*SourceTangentAtInfinity.bracketScale b*
          SourceTangentAtInfinity.bracketGraph b := by
  have he : receiver (flip b) 1 =
      (-b.A⁻¹) • (H (flip b) 0-Matrix.diagonal (Eprime (flip b) 0)) := by
    ext i j
    simp [receiver, pair, PhysicalSource.diag, Matrix.diagonal,
      PhysicalSource.flip, Matrix.smul_apply, smul_eq_mul]
  rw [he, Brent.MatrixEntryWedgeContraction.scalar,
    Brent.MatrixEntryWedgeContraction.subtract_diagonal,
    SourceTangentAtInfinity.polynomial_source_contraction b u,
    SourceTangentAtInfinity.diagonal_source_contraction b u]
  unfold SourceTangentAtInfinity.bracketScale SourceTangentAtInfinity.bracketGraph
  field_simp [u.A, u.T, u.z, u.z1, u.w, u.G]
  ring

/-- Complete original fixed-reference bracket formula. -/
theorem referenceBracket_binding (b : Base K) (u : UnitOpen b)
    (hx : xN b ≠ 0) :
    SourceTangentAtInfinity.referenceBracket b =
      weightedScalar b*(b.A⁻¹*SourceTangentAtInfinity.bracketScale b*
        SourceTangentAtInfinity.bracketGraph b) := by
  have h := bracket_contraction b u hx 1
  rw [receiving_infinity_contraction b u] at h
  exact h

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
