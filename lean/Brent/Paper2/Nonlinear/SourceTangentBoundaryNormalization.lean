import Brent.Paper2.Nonlinear.SourceTangentAtZero

/-! A common scalar in the original two odd boundary matrices.
Extracting it before forming tangent words keeps the scalar quartics
out of all matrix products.  The normalization does not require that
common scalar to be nonzero. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection DonorDivisionBoundary
open ParityBoundaryCoefficients
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def normalizedA (b : Base K) : M2 (K := K) :=
  !![ON b 1 0/(xN b*(b.z+1)^2), -pN1 b/(xN b*(b.z+1)^2);
    pN0 b/(b.A*xN b*(b.z+1)^2), -ON b 1 0/(xN b*(b.z+1)^2)]
def normalizedC (b : Base K) : M2 (K := K) := !![0,-b.A;1,0]

theorem boundaryA_normalized (b : Base K) (ha : b.A ≠ 0)
    (hx : xN b ≠ 0) (hl : lvN b ≠ 0) (hz : b.z+1 ≠ 0) :
    boundaryAValue b = lowerC b • normalizedA b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryAValue, normalizedA, lowerC, oddAN,
      Matrix.smul_apply, smul_eq_mul]
  all_goals field_simp [ha, hx, hl, hz] <;> ring

theorem boundaryC_normalized (b : Base K) :
    boundaryC b = lowerC b • normalizedC b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryC, normalizedC, lowerC, Matrix.smul_apply, smul_eq_mul] <;>
    ring

def normalizedDonorA (b : Base K) (h : Fin 2) : M4 (K := K) :=
  normalizedA b h 0 • donor b 2 + normalizedA b h 1 • donor b 3
def normalizedDonorC (b : Base K) (h : Fin 2) : M4 (K := K) :=
  normalizedC b h 0 • donor b 2 + normalizedC b h 1 • donor b 3

def normalizedCoefficient0 (b : Base K) (h : Fin 2) : M4 (K := K) :=
  -(row b 0 * normalizedDonorC b h) +
    row b 1 * (cg b • normalizedDonorC b h - b.A • normalizedDonorA b h)
def normalizedCoefficient1 (b : Base K) (h : Fin 2) : M4 (K := K) :=
  row b 0 * normalizedDonorA b h + row b 1 * normalizedDonorC b h

theorem donorA_normalized (b : Base K) (ha : b.A ≠ 0)
    (hx : xN b ≠ 0) (hl : lvN b ≠ 0) (hz : b.z+1 ≠ 0) (h : Fin 2) :
    donorA b h = lowerC b • normalizedDonorA b h := by
  unfold donorA normalizedDonorA
  rw [boundaryA_normalized b ha hx hl hz]
  simp only [Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul]

theorem donorC_normalized (b : Base K) (h : Fin 2) :
    donorC b h = lowerC b • normalizedDonorC b h := by
  unfold donorC normalizedDonorC
  rw [boundaryC_normalized]
  simp only [Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul]

theorem coefficient0_normalized (b : Base K) (ha : b.A ≠ 0)
    (hx : xN b ≠ 0) (hl : lvN b ≠ 0) (hz : b.z+1 ≠ 0) (h : Fin 2) :
    coefficient0 b h = lowerC b • normalizedCoefficient0 b h := by
  unfold coefficient0 normalizedCoefficient0
  rw [donorA_normalized b ha hx hl hz h, donorC_normalized]
  simp only [mul_sub, Matrix.mul_smul, smul_sub, smul_add, smul_neg, smul_smul,
    mul_comm]

theorem coefficient1_normalized (b : Base K) (ha : b.A ≠ 0)
    (hx : xN b ≠ 0) (hl : lvN b ≠ 0) (hz : b.z+1 ≠ 0) (h : Fin 2) :
    coefficient1 b h = lowerC b • normalizedCoefficient1 b h := by
  unfold coefficient1 normalizedCoefficient1
  rw [donorA_normalized b ha hx hl hz h, donorC_normalized]
  simp only [Matrix.mul_smul, smul_add]

theorem lowerC_flip (b : Base K) : lowerC (flip b) = lowerC b := rfl

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
