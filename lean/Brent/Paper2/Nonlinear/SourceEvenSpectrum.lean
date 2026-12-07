import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! Exact spectral gaps of the original even source diagonals.
All six numerators factor on the original visible denominator open.
Thus nonvanishing of the normalizing diagonal already guarantees
simple spectrum, without a separate spectral or anchor hypothesis. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def evenDiagonalGap (b : Base K) (i j : Fin 4) : K :=
  E b 0 i * E b 1 j - E b 0 j * E b 1 i

private theorem E_zero_row (b : Base K) (i : Fin 4) :
    E b 0 i = Eraw b 0 i := by
  change Eraw b 0 i * 1 = Eraw b 0 i
  exact mul_one _

private theorem E_one_row (b : Base K) (i : Fin 4) :
    E b 1 i = Eraw b 1 i := by
  change Eraw b 1 i * 1 = Eraw b 1 i
  exact mul_one _

theorem evenDiagonalGap_01 (b : Base K) (u : UnitOpen b) :
    (16*b.T*G b) * evenDiagonalGap b 0 1 = -(b.w*(b.w+b.z)*(k b)^2) := by
  simp only [evenDiagonalGap, E_zero_row, E_one_row]
  change (16*b.T*G b) *
    ((-b.A*b.w*(b.A-b.T)*f b/(8*b.T*G b)) * ((b.A-b.T)*(k b)*(b.w+b.z)/(8*b.A*b.T*(b.A+1))) -
      (-b.w*(k b)*(b.T+1)/(8*b.T*(b.A+1))) * ((b.T+1)*(b.w+b.z)*W b/(8*b.T*G b))) = -(b.w*(b.w+b.z)*(k b)^2)
  field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z2, u.G]
  try simp only [G, G0, k, f, W, L]
  ring

theorem evenDiagonalGap_02 (b : Base K) (u : UnitOpen b) :
    (16*b.T*(b.A+1)*(b.z+2)) * evenDiagonalGap b 0 2 = b.A*b.z*(b.T+1) := by
  simp only [evenDiagonalGap, E_zero_row, E_one_row]
  change (16*b.T*(b.A+1)*(b.z+2)) *
    ((-b.A*b.w*(b.A-b.T)*f b/(8*b.T*G b)) * (-b.z*(b.A-b.T)*(b.T+1)/(8*b.T*(b.A+1))) -
      (b.A*b.z*((b.T+1)^2*b.w*(b.z+2)-4*b.T)/(8*b.T*(b.A+1)*(b.w+b.z)*(b.z+2))) * ((b.T+1)*(b.w+b.z)*W b/(8*b.T*G b))) = b.A*b.z*(b.T+1)
  field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z2, u.G]
  try simp only [G, G0, k, f, W, L]
  ring

theorem evenDiagonalGap_03 (b : Base K) (u : UnitOpen b) :
    (16*k b*(b.z+2)) * evenDiagonalGap b 0 3 = b.z*(b.A-b.T) := by
  simp only [evenDiagonalGap, E_zero_row, E_one_row]
  change (16*k b*(b.z+2)) *
    ((-b.A*b.w*(b.A-b.T)*f b/(8*b.T*G b)) * (-b.z*L b/(8*b.A*b.w*(k b)*(b.z+2))) -
      (b.z*(b.A-b.T)*(b.T+1)/(8*(k b))) * ((b.T+1)*(b.w+b.z)*W b/(8*b.T*G b))) = b.z*(b.A-b.T)
  field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z2, u.G]
  try simp only [G, G0, k, f, W, L]
  ring

theorem evenDiagonalGap_12 (b : Base K) (u : UnitOpen b) :
    (16*b.T*(b.A+1)^2*(b.z+2)) * evenDiagonalGap b 1 2 = b.z*(b.A-b.T)*k b := by
  simp only [evenDiagonalGap, E_zero_row, E_one_row]
  change (16*b.T*(b.A+1)^2*(b.z+2)) *
    ((-b.w*(k b)*(b.T+1)/(8*b.T*(b.A+1))) * (-b.z*(b.A-b.T)*(b.T+1)/(8*b.T*(b.A+1))) -
      (b.A*b.z*((b.T+1)^2*b.w*(b.z+2)-4*b.T)/(8*b.T*(b.A+1)*(b.w+b.z)*(b.z+2))) * ((b.A-b.T)*(k b)*(b.w+b.z)/(8*b.A*b.T*(b.A+1)))) = b.z*(b.A-b.T)*k b
  field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z2, u.G]
  try simp only [G, G0, k, f, W, L]
  ring

theorem evenDiagonalGap_13 (b : Base K) (u : UnitOpen b) :
    (16*(b.A+1)*(b.z+2)) * evenDiagonalGap b 1 3 = -(b.z*(b.T+1)) := by
  simp only [evenDiagonalGap, E_zero_row, E_one_row]
  change (16*(b.A+1)*(b.z+2)) *
    ((-b.w*(k b)*(b.T+1)/(8*b.T*(b.A+1))) * (-b.z*L b/(8*b.A*b.w*(k b)*(b.z+2))) -
      (b.z*(b.A-b.T)*(b.T+1)/(8*(k b))) * ((b.A-b.T)*(k b)*(b.w+b.z)/(8*b.A*b.T*(b.A+1)))) = -(b.z*(b.T+1))
  field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z2, u.G]
  try simp only [G, G0, k, f, W, L]
  ring

theorem evenDiagonalGap_23 (b : Base K) (u : UnitOpen b) :
    (16*b.w*(b.w+b.z)*(b.A+1)*k b*(b.z+2)^2) * evenDiagonalGap b 2 3 = G b*b.z^2 := by
  simp only [evenDiagonalGap, E_zero_row, E_one_row]
  change (16*b.w*(b.w+b.z)*(b.A+1)*k b*(b.z+2)^2) *
    ((b.A*b.z*((b.T+1)^2*b.w*(b.z+2)-4*b.T)/(8*b.T*(b.A+1)*(b.w+b.z)*(b.z+2))) * (-b.z*L b/(8*b.A*b.w*(k b)*(b.z+2))) -
      (b.z*(b.A-b.T)*(b.T+1)/(8*(k b))) * (-b.z*(b.A-b.T)*(b.T+1)/(8*b.T*(b.A+1)))) = G b*b.z^2
  field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z2, u.G]
  try simp only [G, G0, k, f, W, L]
  ring

theorem evenDiagonalGap_swap (b : Base K) (i j : Fin 4) :
    evenDiagonalGap b j i = -evenDiagonalGap b i j := by
  unfold evenDiagonalGap
  ring

private theorem gap_ne_of_clear {c x y : K} (h : c*x=y) (hy : y≠0) : x≠0 := by
  intro hx
  apply hy
  rw [← h, hx, mul_zero]

/-- The two additional factors in the gap table are already forced
by the original normalizing diagonal. They are not extra assumptions. -/
theorem evenDiagonalGap_ne (b : Base K) (u : UnitOpen b)
    (hE : ∀ i : Fin 4, E b 1 i≠0) (i j : Fin 4) (hij : i≠j) :
    evenDiagonalGap b i j≠0 := by
  have hT : b.T+1≠0 := by
    intro hz
    apply hE 0
    rw [E_one_row]
    change (b.T+1)*(b.w+b.z)*W b/(8*b.T*G b)=0
    rw [hz]
    simp
  have hA : b.A-b.T≠0 := by
    intro hz
    apply hE 1
    rw [E_one_row]
    change (b.A-b.T)*k b*(b.w+b.z)/(8*b.A*b.T*(b.A+1))=0
    rw [hz]
    simp
  have hk : k b≠0 := u.k
  have h01 : evenDiagonalGap b 0 1≠0 :=
    gap_ne_of_clear (evenDiagonalGap_01 b u)
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero u.w u.wz) (pow_ne_zero 2 hk)))
  have h02 : evenDiagonalGap b 0 2≠0 :=
    gap_ne_of_clear (evenDiagonalGap_02 b u) (mul_ne_zero (mul_ne_zero u.A u.z) hT)
  have h03 : evenDiagonalGap b 0 3≠0 :=
    gap_ne_of_clear (evenDiagonalGap_03 b u) (mul_ne_zero u.z hA)
  have h12 : evenDiagonalGap b 1 2≠0 :=
    gap_ne_of_clear (evenDiagonalGap_12 b u) (mul_ne_zero (mul_ne_zero u.z hA) hk)
  have h13 : evenDiagonalGap b 1 3≠0 :=
    gap_ne_of_clear (evenDiagonalGap_13 b u) (neg_ne_zero.mpr (mul_ne_zero u.z hT))
  have h23 : evenDiagonalGap b 2 3≠0 :=
    gap_ne_of_clear (evenDiagonalGap_23 b u) (mul_ne_zero u.G (pow_ne_zero 2 u.z))
  have h10 : evenDiagonalGap b 1 0≠0 := by rw [evenDiagonalGap_swap]; exact neg_ne_zero.mpr h01
  have h20 : evenDiagonalGap b 2 0≠0 := by rw [evenDiagonalGap_swap]; exact neg_ne_zero.mpr h02
  have h30 : evenDiagonalGap b 3 0≠0 := by rw [evenDiagonalGap_swap]; exact neg_ne_zero.mpr h03
  have h21 : evenDiagonalGap b 2 1≠0 := by rw [evenDiagonalGap_swap]; exact neg_ne_zero.mpr h12
  have h31 : evenDiagonalGap b 3 1≠0 := by rw [evenDiagonalGap_swap]; exact neg_ne_zero.mpr h13
  have h32 : evenDiagonalGap b 3 2≠0 := by rw [evenDiagonalGap_swap]; exact neg_ne_zero.mpr h23
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | assumption

/-- Simple spectrum of the original normalized even diagonal
follows entirely from its visible source and reference units. -/
theorem evenDiagonalRatio_injective (b : Base K) (u : UnitOpen b)
    (hE : ∀ i : Fin 4, E b 1 i≠0) :
    Function.Injective (fun i : Fin 4 => E b 0 i / E b 1 i) := by
  intro i j he
  by_contra hij
  apply evenDiagonalGap_ne b u hE i j hij
  exact sub_eq_zero.mpr ((div_eq_div_iff (hE i) (hE j)).mp he)

end Brent.Paper2.Nonlinear.PhysicalSource
