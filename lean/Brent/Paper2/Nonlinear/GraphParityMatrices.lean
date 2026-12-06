import Brent.Paper2.Nonlinear.GraphParityScalar
import Brent.Paper2.GraphMatrixCoordinates

/-! Exact exchange of the original even and odd graph matrices.
The dependent coordinate is the original `cgraph`, and both graph
determinant conditions transport through an explicit nonzero scalar. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphParityMatrices
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem rawP_transform (A T c : K) (ht : T≠0) (ha : A+1≠0)
    (hm : A-T≠0) (hp : T+1≠0) :
    MarkedGraph.rawP A (-T) c =
      fun i j => -(MarkedGraph.rawP A T c i j*MarkedGraph.had A T i j) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MarkedGraph.rawP, MarkedGraph.had] <;>
    field_simp [ht, ha, hm, hp] <;> ring

theorem rawQ_transform (A T : K) (ha : A+1≠0)
    (hm : A-T≠0) (hp : A+T≠0) (ht : T+1≠0) :
    MarkedGraph.rawQ A (-T) =
      ((A+T)^2/(A-T)^2) •
        (fun i j => MarkedGraph.rawQ A T i j*MarkedGraph.had A T i j) := by
  have hmt : A + -T ≠ 0 := by simpa [sub_eq_add_neg] using hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MarkedGraph.rawQ, MarkedGraph.had, ActualGraph.q,
      Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [ha, hm, hmt, hp, ht] <;> ring

theorem had_inverse (A T : K) (hm : A-T≠0) (hp : A+T≠0)
    (htp : T+1≠0) (htm : T-1≠0) (i j : Fin 2) :
    MarkedGraph.had A T i j*MarkedGraph.had A (-T) i j=1 := by
  have hmt : 1-T≠0 := by simpa only [neg_sub] using neg_ne_zero.mpr htm
  have hmt' : -T+1≠0 := by simpa [sub_eq_add_neg, add_comm] using hmt
  fin_cases i <;> fin_cases j <;>
    simp [MarkedGraph.had] <;>
    field_simp [hm, hp, htp, htm, hmt, hmt'] <;> ring

/-- This pencil identity holds before imposing the dependent graph
coordinate. The same fixed entry multipliers act on both matrices. -/
theorem pencil_transform (A T z y c : K)
    (ht : T≠0) (ha : A+1≠0) (hm : A-T≠0) (hp : A+T≠0)
    (htp : T+1≠0) (hz : z+1≠0) :
    (-z/(z+1)) • MarkedGraph.rawP A (-T) c +
      (y*(A-T)^2/((A+T)^2*(z+1))) • MarkedGraph.rawQ A (-T) =
      (z+1)⁻¹ • (fun i j =>
        (z • MarkedGraph.rawP A T c + y • MarkedGraph.rawQ A T) i j *
          MarkedGraph.had A T i j) := by
  rw [rawP_transform A T c ht ha hm htp, rawQ_transform A T ha hm hp htp]
  ext i j
  change (-z/(z+1)) * (-(MarkedGraph.rawP A T c i j*MarkedGraph.had A T i j)) +
      (y*(A-T)^2/((A+T)^2*(z+1))) *
        (((A+T)^2/(A-T)^2)*(MarkedGraph.rawQ A T i j*MarkedGraph.had A T i j)) =
      (z+1)⁻¹*((z*MarkedGraph.rawP A T c i j+y*MarkedGraph.rawQ A T i j)*
        MarkedGraph.had A T i j)
  field_simp [hm, hp, hz] <;> ring

/-- The original graph matrix, with its prescribed dependent coordinate. -/
def evenCoordinates (b : GraphBase K) : Matrix (Fin 2) (Fin 2) K :=
  b.z • MarkedGraph.rawP b.A b.T (ActualGraph.cgraph b.A b.T b.z b.y) +
    b.y • MarkedGraph.rawQ b.A b.T

def oddCoordinates (b : GraphBase K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => evenCoordinates b i j*MarkedGraph.had b.A b.T i j

theorem evenCoordinates_transform (b : GraphBase K)
    (ht : b.T≠0) (ha : b.A+1≠0) (hm : b.A-b.T≠0) (hp : b.A+b.T≠0)
    (htp : b.T+1≠0) (hz : b.z+1≠0) :
    evenCoordinates (graphParityInvolution b) = (b.z+1)⁻¹ • oddCoordinates b := by
  unfold evenCoordinates oddCoordinates
  rw [graphParity_cgraph b hp hm hz]
  dsimp only [graphParityInvolution]
  exact pencil_transform b.A b.T b.z b.y _ ht ha hm hp htp hz

theorem oddCoordinates_transform (b : GraphBase K)
    (ht : b.T≠0) (ha : b.A+1≠0) (hm : b.A-b.T≠0) (hp : b.A+b.T≠0)
    (htp : b.T+1≠0) (htm : b.T-1≠0) (hz : b.z+1≠0) :
    oddCoordinates (graphParityInvolution b) = (b.z+1)⁻¹ • evenCoordinates b := by
  unfold oddCoordinates
  rw [evenCoordinates_transform b ht ha hm hp htp hz]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, oddCoordinates, graphParityInvolution]
  rw [mul_assoc, mul_assoc, had_inverse b.A b.T hm hp htp htm, mul_one]

/-- The transformed even graph is invertible exactly when the original
odd graph is. This is transport of nonvanishing, not a residue zero test. -/
theorem evenCoordinates_det_ne (b : GraphBase K)
    (ht : b.T≠0) (ha : b.A+1≠0) (hm : b.A-b.T≠0) (hp : b.A+b.T≠0)
    (htp : b.T+1≠0) (hz : b.z+1≠0) :
    (evenCoordinates (graphParityInvolution b)).det≠0 ↔ (oddCoordinates b).det≠0 := by
  rw [evenCoordinates_transform b ht ha hm hp htp hz, Matrix.det_smul]
  simp [hz]

theorem oddCoordinates_det_ne (b : GraphBase K)
    (ht : b.T≠0) (ha : b.A+1≠0) (hm : b.A-b.T≠0) (hp : b.A+b.T≠0)
    (htp : b.T+1≠0) (htm : b.T-1≠0) (hz : b.z+1≠0) :
    (oddCoordinates (graphParityInvolution b)).det≠0 ↔ (evenCoordinates b).det≠0 := by
  rw [oddCoordinates_transform b ht ha hm hp htp htm hz, Matrix.det_smul]
  simp [hz]

end Brent.Paper2.Nonlinear.Receiving.GraphParityMatrices
