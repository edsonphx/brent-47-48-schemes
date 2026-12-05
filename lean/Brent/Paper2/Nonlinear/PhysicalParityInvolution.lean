import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! The exact Möbius and sign involution of the original physical
source, with its explicit denominator open and polynomial covariance. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Brent.Paper2.Nonlinear.PhysicalSource

variable {K : Type*} [Field K] [CharZero K]

def parityInvolution (b : Base K) : Base K :=
  { b with T := -b.T, z := -b.z / (b.z + 1), w := -b.w / (b.z + 1) }

theorem parityInvolution_z1 (b : Base K) (hz : b.z + 1 ≠ 0) :
    (parityInvolution b).z + 1 = (b.z + 1)⁻¹ := by
  dsimp [parityInvolution]
  field_simp [hz]
  ring

theorem parityInvolution_z2 (b : Base K) (hz : b.z + 1 ≠ 0) :
    (parityInvolution b).z + 2 = (b.z + 2) / (b.z + 1) := by
  dsimp [parityInvolution]
  field_simp [hz]
  ring

theorem parityInvolution_wz (b : Base K) :
    (parityInvolution b).w + (parityInvolution b).z =
      -(b.w + b.z) / (b.z + 1) := by
  simp [parityInvolution, add_div] <;> ring

theorem parityInvolution_twice (b : Base K) (hz : b.z + 1 ≠ 0) :
    parityInvolution (parityInvolution b) = b := by
  cases b with
  | mk A T s r z w =>
    simp only [parityInvolution, neg_neg, Base.mk.injEq, and_true, true_and]
    constructor <;>
      field_simp [hz] <;> ring

theorem parityInvolution_flip (b : Base K) :
    parityInvolution (flip b) = flip (parityInvolution b) := rfl

theorem parityInvolution_k (b : Base K) : k (parityInvolution b) = k b := by
  simp [k, parityInvolution]

theorem parityInvolution_sourceDen (b : Base K) :
    sourceDen (parityInvolution b) = -sourceDen b := by
  simp [sourceDen, k, parityInvolution]

theorem parityInvolution_f (b : Base K) (hz : b.z + 1 ≠ 0) :
    f (parityInvolution b) = -f b / (b.z + 1)^2 := by
  simp only [f, parityInvolution]
  field_simp [hz]
  ring

theorem parityInvolution_W (b : Base K) (hz : b.z + 1 ≠ 0) :
    W (parityInvolution b) = -W b / (b.z + 1)^2 := by
  simp only [W, parityInvolution]
  field_simp [hz]
  ring

theorem parityInvolution_G (b : Base K) (hz : b.z + 1 ≠ 0) :
    G (parityInvolution b) = -G b / (b.z + 1)^2 := by
  simp only [G, G0, k, parityInvolution]
  field_simp [hz]
  ring

theorem parityInvolution_L (b : Base K) (hz : b.z + 1 ≠ 0) :
    L (parityInvolution b) =
      -(L b + 4*b.A*b.T*b.w*(b.z+2)) / (b.z + 1)^2 := by
  simp only [L, parityInvolution]
  field_simp [hz]
  ring

/-- The graph Möbius transform preserves the original explicit unit open. -/
theorem UnitOpen.parityInvolution {b : Base K} (u : UnitOpen b) :
    UnitOpen (parityInvolution b) := by
  refine ⟨u.A, neg_ne_zero.mpr u.T, u.A1, ?_, u.sr, u.sr1,
    div_ne_zero (neg_ne_zero.mpr u.z) u.z1, ?_, ?_,
    div_ne_zero (neg_ne_zero.mpr u.w) u.z1, ?_, ?_⟩
  · change b.A + (-b.T)^2 ≠ 0
    simpa using u.k
  · rw [parityInvolution_z1 b u.z1]
    exact inv_ne_zero u.z1
  · rw [parityInvolution_z2 b u.z1]
    exact div_ne_zero u.z2 u.z1
  · rw [parityInvolution_wz]
    exact div_ne_zero (neg_ne_zero.mpr u.wz) u.z1
  · rw [parityInvolution_G b u.z1]
    exact div_ne_zero (neg_ne_zero.mpr u.G) (pow_ne_zero 2 u.z1)

def parityEvenIndex (h : Fin 2) : Fin 4 := ![0, 1] h
def parityOddIndex (h : Fin 2) : Fin 4 := ![2, 3] h
def parityLeftSign (i : Fin 4) : K := ![1, 1, 1, -1] i
def parityRightSign (j : Fin 4) : K := ![1, 1, -1, 1] j
def parityColumnSwap (j : Fin 8) : Fin 8 := Fin.ofNat 8 (j.val + 4)

end Brent.Paper2.Nonlinear.PhysicalSource
