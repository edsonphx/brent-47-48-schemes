import Brent.Paper2.Data
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Short factor rows for kernel checking the unchanged integral DPS48 tensor.
Each finite vector is proved equal to the corresponding entries of the original
ordered array before it is used in any tensor identity. Split each row proof
into its 48 term indices so each equality reduces by reflexivity. -/
namespace Brent.Paper2

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def dps48URows (a : MatEntry) : Term48 → Int :=
  ![![![-2, -2, 0, 0, 2, 2, 0, 2, 0, 1, -2, 0, 0, 0, 1, 2, 2, -2, 0, -2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, -2, -2, 0, 1, 1, 2, 2, -2, 0],
      ![2, 0, 0, 0, 2, 2, 0, 2, 0, 0, -2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, -2, 2, -2, 2, 0, -2, 0, 2, 0, 2, 0, 2, -2, 1, 1, 1, -2, 2, 0, 0, 0, 2, 2, 0, -1],
      ![2, 0, -1, -2, 2, -2, 0, 2, -2, 0, -2, 0, 1, 2, 1, -2, 0, 2, 0, -2, 2, 2, 0, 2, 0, 2, 0, 2, -2, 0, 0, 2, -2, -2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 1, -2, 2, 0, 0],
      ![2, 0, 0, -2, -2, 2, -1, -2, -2, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, -2, 0, 0, 1, 2, 0, 2, 0, 2, -2, 2, 0, 0, 2, -2, 0, 2, 0, 1, 0, 0, 2, 2, 0, 0, 2, -2, 0, -1]],
    ![![-2, 2, 0, 0, -2, -2, 0, -2, 0, 1, 2, -2, 0, 0, 1, -2, 2, -2, -2, -2, 0, 0, 0, -2, -2, 2, 0, 0, -2, 0, 0, 0, -2, 0, 2, 2, 0, 0, 0, 2, -2, 0, 1, 1, 2, 2, -2, 0],
      ![2, 0, 0, 0, -2, -2, 0, -2, 0, 0, 2, 0, 0, 0, 0, -2, 2, 2, 0, 2, 0, -2, 0, 2, -2, -2, 2, 0, 2, 0, -2, -2, -2, 0, 2, -2, 1, 1, 1, 2, 2, 0, 0, 0, 2, 2, 0, -1],
      ![2, 0, 1, -2, -2, 2, 0, -2, 2, 0, 2, 2, -1, 2, -1, 2, 0, 2, 2, -2, -2, 0, 0, -2, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, -1, -2, 2, 0, 0],
      ![2, 0, 0, -2, 2, -2, 1, 2, 2, 0, -2, 0, 0, 0, 0, -2, 0, 2, 0, -2, 0, 2, -1, -2, 0, 2, 0, 2, 2, 2, 0, 2, -2, 2, 0, 2, 0, -1, 0, 0, 2, -2, 0, 0, 2, -2, 0, 1]],
    ![![2, 2, 0, 0, 2, -2, 0, 2, -2, 1, 2, 0, 0, 0, -1, 2, -2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, -2, 0, 0, -2, -2, 0, 0, 2, 0, 0, 0, 2, -2, 0, -1, 1, -2, 2, 2, 0],
      ![-2, 0, 0, 0, 2, -2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 2, 2, -2, -2, -2, 0, 0, 0, -2, 0, -2, 2, -2, 2, 0, 2, 0, -2, 0, 0, -2, 1, 1, -1, -2, 2, 0, 0, 0, -2, 2, 0, 1],
      ![-2, 0, 1, 2, 2, 2, 0, 2, 0, 0, 2, 0, 1, -2, -1, -2, 0, -2, 0, 2, -2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, -2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 1, 2, 2, 0, 0],
      ![-2, 0, 0, -2, -2, -2, 1, -2, 0, 0, -2, 2, 0, 0, 0, 2, 0, -2, -2, 2, 0, 0, 1, 2, -2, 2, 0, 0, 2, 2, 0, 0, -2, -2, -2, 2, 0, 1, 0, 0, 2, 2, 0, 0, -2, -2, 0, 1]],
    ![![-2, -2, 0, 0, 2, 2, 0, -2, -2, -1, -2, -2, 0, 0, 1, -2, -2, 2, 2, 2, 0, 0, 0, 2, 0, -2, 0, -2, -2, 0, 0, 0, -2, 0, 0, 2, 0, 0, 0, -2, -2, 0, 1, -1, 2, -2, 2, 0],
      ![2, 0, 0, 0, 2, 2, 0, -2, 2, 0, -2, 0, 0, 0, 0, -2, 2, -2, 0, -2, 0, -2, 0, -2, 0, 2, 2, 2, 2, 0, -2, 2, -2, 0, 0, -2, -1, -1, 1, 2, 2, 0, 0, 0, 2, -2, 0, -1],
      ![2, 0, 1, 2, 2, -2, 0, -2, 0, 0, -2, 2, 1, -2, -1, 2, 0, -2, -2, 2, 2, 0, 0, 2, 2, -2, 0, 0, 2, 0, 0, 0, 2, -2, -2, 2, 0, 0, 0, 0, 2, 0, 0, 1, -2, -2, 0, 0],
      ![2, 0, 0, -2, -2, 2, 1, 2, 0, 0, 2, 0, 0, 0, 0, -2, 0, -2, 0, 2, 0, 2, 1, 2, -2, -2, 0, 0, 2, 2, 0, -2, -2, 2, 2, 2, 0, 1, 0, 0, 2, -2, 0, 0, 2, 2, 0, 1]]] a.1 a.2

private theorem dps48_u_row_0_0 :
    ∀ s : Term48, dps48Int.u s (0, 0) = dps48URows (0, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_0_1 :
    ∀ s : Term48, dps48Int.u s (0, 1) = dps48URows (0, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_0_2 :
    ∀ s : Term48, dps48Int.u s (0, 2) = dps48URows (0, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_0_3 :
    ∀ s : Term48, dps48Int.u s (0, 3) = dps48URows (0, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_1_0 :
    ∀ s : Term48, dps48Int.u s (1, 0) = dps48URows (1, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_1_1 :
    ∀ s : Term48, dps48Int.u s (1, 1) = dps48URows (1, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_1_2 :
    ∀ s : Term48, dps48Int.u s (1, 2) = dps48URows (1, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_1_3 :
    ∀ s : Term48, dps48Int.u s (1, 3) = dps48URows (1, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_2_0 :
    ∀ s : Term48, dps48Int.u s (2, 0) = dps48URows (2, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_2_1 :
    ∀ s : Term48, dps48Int.u s (2, 1) = dps48URows (2, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_2_2 :
    ∀ s : Term48, dps48Int.u s (2, 2) = dps48URows (2, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_2_3 :
    ∀ s : Term48, dps48Int.u s (2, 3) = dps48URows (2, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_3_0 :
    ∀ s : Term48, dps48Int.u s (3, 0) = dps48URows (3, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_3_1 :
    ∀ s : Term48, dps48Int.u s (3, 1) = dps48URows (3, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_3_2 :
    ∀ s : Term48, dps48Int.u s (3, 2) = dps48URows (3, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_u_row_3_3 :
    ∀ s : Term48, dps48Int.u s (3, 3) = dps48URows (3, 3) s := by
  intro s
  fin_cases s <;> rfl

theorem dps48_u_rows (s : Term48) (a : MatEntry) :
    dps48Int.u s a = dps48URows a s := by
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> first
  | exact dps48_u_row_0_0 s
  | exact dps48_u_row_0_1 s
  | exact dps48_u_row_0_2 s
  | exact dps48_u_row_0_3 s
  | exact dps48_u_row_1_0 s
  | exact dps48_u_row_1_1 s
  | exact dps48_u_row_1_2 s
  | exact dps48_u_row_1_3 s
  | exact dps48_u_row_2_0 s
  | exact dps48_u_row_2_1 s
  | exact dps48_u_row_2_2 s
  | exact dps48_u_row_2_3 s
  | exact dps48_u_row_3_0 s
  | exact dps48_u_row_3_1 s
  | exact dps48_u_row_3_2 s
  | exact dps48_u_row_3_3 s

def dps48VRows (a : MatEntry) : Term48 → Int :=
  ![![![0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 1, 0, -1, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1, -1, -1, 0, 0, -1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, -1, 1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, -1, -1, 0, 1, -1, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0],
      ![0, 1, 0, 0, 1, 0, 0, -1, -1, 1, 0, 1, -1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, -1, 0, -1, -1, -1, 1, 0, 0, -1, 0, 0, -1, 1, 0, 0, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, -1, 0, 0, 0, 1, 1, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 1, 1, 1, -1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
      ![0, -1, 0, 0, 1, 1, 0, 0, 1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, -1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 1, -1, -1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, 1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, -1, 1, 0, 0, 1, 0, 0, 1, 0, 1, -1, 0, 0, 1, 1, 0, 1, 0, 0, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, 0]],
    ![![1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0, 0, 0, 1, 1, 1, 0, 1, -1, 0, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1],
      ![0, 0, 0, 0, 0, 1, -1, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 0, 0, 0, -1, -1, -1, 0, -1, 1, 0, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, 1, 0, -1, 1, 0, 1, 0, 0, 0, -1, 0, 1, 1, 0, 1, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0]]] a.1 a.2

private theorem dps48_v_row_0_0 :
    ∀ s : Term48, dps48Int.v s (0, 0) = dps48VRows (0, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_0_1 :
    ∀ s : Term48, dps48Int.v s (0, 1) = dps48VRows (0, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_0_2 :
    ∀ s : Term48, dps48Int.v s (0, 2) = dps48VRows (0, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_0_3 :
    ∀ s : Term48, dps48Int.v s (0, 3) = dps48VRows (0, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_1_0 :
    ∀ s : Term48, dps48Int.v s (1, 0) = dps48VRows (1, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_1_1 :
    ∀ s : Term48, dps48Int.v s (1, 1) = dps48VRows (1, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_1_2 :
    ∀ s : Term48, dps48Int.v s (1, 2) = dps48VRows (1, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_1_3 :
    ∀ s : Term48, dps48Int.v s (1, 3) = dps48VRows (1, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_2_0 :
    ∀ s : Term48, dps48Int.v s (2, 0) = dps48VRows (2, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_2_1 :
    ∀ s : Term48, dps48Int.v s (2, 1) = dps48VRows (2, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_2_2 :
    ∀ s : Term48, dps48Int.v s (2, 2) = dps48VRows (2, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_2_3 :
    ∀ s : Term48, dps48Int.v s (2, 3) = dps48VRows (2, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_3_0 :
    ∀ s : Term48, dps48Int.v s (3, 0) = dps48VRows (3, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_3_1 :
    ∀ s : Term48, dps48Int.v s (3, 1) = dps48VRows (3, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_3_2 :
    ∀ s : Term48, dps48Int.v s (3, 2) = dps48VRows (3, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_v_row_3_3 :
    ∀ s : Term48, dps48Int.v s (3, 3) = dps48VRows (3, 3) s := by
  intro s
  fin_cases s <;> rfl

theorem dps48_v_rows (s : Term48) (a : MatEntry) :
    dps48Int.v s a = dps48VRows a s := by
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> first
  | exact dps48_v_row_0_0 s
  | exact dps48_v_row_0_1 s
  | exact dps48_v_row_0_2 s
  | exact dps48_v_row_0_3 s
  | exact dps48_v_row_1_0 s
  | exact dps48_v_row_1_1 s
  | exact dps48_v_row_1_2 s
  | exact dps48_v_row_1_3 s
  | exact dps48_v_row_2_0 s
  | exact dps48_v_row_2_1 s
  | exact dps48_v_row_2_2 s
  | exact dps48_v_row_2_3 s
  | exact dps48_v_row_3_0 s
  | exact dps48_v_row_3_1 s
  | exact dps48_v_row_3_2 s
  | exact dps48_v_row_3_3 s

def dps48WRows (a : MatEntry) : Term48 → Int :=
  ![![![0, -4, 0, 0, 0, 0, 0, 0, 1, 8, 0, 2, 0, 0, -4, 2, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 2, 0, -4, 0, 0, 0, -1, 0, 0, 4, -8, -4, 2, 0, 0, 4, 2, 0, 0, -4],
      ![0, 0, 0, -4, 0, 0, 8, 0, -1, 0, 0, -2, -8, 4, 4, -2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -2, 4, 0, 0, 0, 0, 1, 0, 0, -4, 0, 0, -2, 0, 0, 4, -2, 0, 0, -4],
      ![0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 1, 8, -4, -4, 2, -2, 0, -1, 2, 0, 1, 0, -2, -1, 0, 0, 1, 0, 0, -4, -1, 0, 2, -1, 0, 0, 4, -8, -2, 0, 0, 0, -4, 2, 0, 0, -4],
      ![0, -4, 0, 2, 0, 0, -8, 0, 1, 8, -2, 1, 0, 0, -4, 0, 2, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 2, -4, 0, -1, 0, -2, 1, 0, 0, 4, 0, -2, 2, 0, 0, 4, 0, 2, 0, 4]],
    ![![0, 4, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 4, 0, 0, 2, -2, 0, 0, 0, 0, 0, 1, 0, 0, 1, -2, 0, 4, 0, 0, 0, -1, 0, 8, -4, 0, 4, 0, 0, 8, -4, 2, 0, 0, 4],
      ![0, 0, 8, -4, 0, -2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 0, 0, -2, 2, 0, 0, 0, 8, 0, -1, 0, 0, -1, 2, 4, 0, 0, 0, 0, 1, 0, 0, -4, 0, 0, 0, 0, 0, 4, -2, 0, 0, -4],
      ![0, 0, -8, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, -4, -4, 0, -2, 0, -1, 0, 0, -1, 0, 2, 1, 0, 0, 1, 0, 0, 4, 1, 0, -2, -1, 2, 8, -4, 0, 2, 0, 0, 0, -4, 2, 0, 0, 4],
      ![0, 4, 0, 2, 0, 0, 0, 2, -1, 0, 0, -1, 0, 0, 4, 0, 2, 2, -1, 0, 0, -1, -8, 0, 1, 0, 0, 1, -2, -4, 0, -1, 0, 2, 1, 0, 0, 4, 0, 2, 0, 0, 8, -4, 0, 2, 0, 4]],
    ![![-2, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 2, 0, 0, 4, 2, 4, 0, 0, 0, 0, 0, 0, 0, -1, 0, 4, 1, 0, 0, 0, 0, 2, 0, -1, 0, 0, 4, 8, 0, 2, 0, 0, 4, 0, 0, 4, 4],
      ![2, 0, 0, 0, 0, 0, -8, 0, -1, 0, 0, -2, -8, 0, -4, -2, 0, 0, 0, 0, -4, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, -2, -4, 1, 0, 0, -4, 0, 0, -2, 4, 0, 4, 0, 0, 0, 4],
      ![0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 8, 0, 4, 2, 2, 0, 1, -2, 4, 1, 0, 0, -1, 2, 4, -1, 0, 0, 0, 1, 2, 2, -1, 0, 0, 4, 8, 2, 0, 0, 0, -4, 0, 0, 0, 4],
      ![-2, 0, 0, -2, 2, 0, 8, 0, 1, 8, 2, 1, 0, 0, 4, 0, 2, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, -1, 0, 0, 4, 0, -2, 2, -4, 0, 4, 0, 0, 4, -4]],
    ![![2, 0, 0, 0, 0, -2, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 4, -2, 2, 0, 0, 0, 0, 0, -1, 0, 4, -1, 0, 0, 0, 0, 2, 0, 1, 0, -8, 4, 0, 0, 0, 0, 8, 4, 0, 0, 4, 4],
      ![-2, 0, 8, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 4, 0, 0, 2, -2, 0, 4, 0, -8, 0, 1, 0, 0, 1, 0, 0, 0, 0, -2, 4, -1, 0, 0, 4, 0, 0, 0, -4, 0, -4, 0, 0, 0, -4],
      ![0, 0, -8, 2, 0, -2, 0, 0, 1, 0, 0, 1, 0, 0, -4, 0, 2, 0, 1, 0, -4, -1, 0, 0, -1, -2, 4, 1, 0, 0, 0, -1, 2, -2, 1, 2, -8, 4, 0, -2, 0, 0, 0, 4, 0, 0, 0, 4],
      ![2, 0, 0, -2, 2, 0, 0, 2, 1, 0, 0, -1, 0, 0, 4, 0, 2, -2, 1, 0, 0, -1, 8, 0, 1, 0, 0, -1, 0, 0, 0, 1, 0, -2, 1, 0, 0, -4, 0, 2, 0, 4, 8, 4, 0, 0, 4, 4]]] a.1 a.2

private theorem dps48_w_row_0_0 :
    ∀ s : Term48, dps48Int.w s (0, 0) = dps48WRows (0, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_0_1 :
    ∀ s : Term48, dps48Int.w s (0, 1) = dps48WRows (0, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_0_2 :
    ∀ s : Term48, dps48Int.w s (0, 2) = dps48WRows (0, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_0_3 :
    ∀ s : Term48, dps48Int.w s (0, 3) = dps48WRows (0, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_1_0 :
    ∀ s : Term48, dps48Int.w s (1, 0) = dps48WRows (1, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_1_1 :
    ∀ s : Term48, dps48Int.w s (1, 1) = dps48WRows (1, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_1_2 :
    ∀ s : Term48, dps48Int.w s (1, 2) = dps48WRows (1, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_1_3 :
    ∀ s : Term48, dps48Int.w s (1, 3) = dps48WRows (1, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_2_0 :
    ∀ s : Term48, dps48Int.w s (2, 0) = dps48WRows (2, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_2_1 :
    ∀ s : Term48, dps48Int.w s (2, 1) = dps48WRows (2, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_2_2 :
    ∀ s : Term48, dps48Int.w s (2, 2) = dps48WRows (2, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_2_3 :
    ∀ s : Term48, dps48Int.w s (2, 3) = dps48WRows (2, 3) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_3_0 :
    ∀ s : Term48, dps48Int.w s (3, 0) = dps48WRows (3, 0) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_3_1 :
    ∀ s : Term48, dps48Int.w s (3, 1) = dps48WRows (3, 1) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_3_2 :
    ∀ s : Term48, dps48Int.w s (3, 2) = dps48WRows (3, 2) s := by
  intro s
  fin_cases s <;> rfl

private theorem dps48_w_row_3_3 :
    ∀ s : Term48, dps48Int.w s (3, 3) = dps48WRows (3, 3) s := by
  intro s
  fin_cases s <;> rfl

theorem dps48_w_rows (s : Term48) (a : MatEntry) :
    dps48Int.w s a = dps48WRows a s := by
  rcases a with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> first
  | exact dps48_w_row_0_0 s
  | exact dps48_w_row_0_1 s
  | exact dps48_w_row_0_2 s
  | exact dps48_w_row_0_3 s
  | exact dps48_w_row_1_0 s
  | exact dps48_w_row_1_1 s
  | exact dps48_w_row_1_2 s
  | exact dps48_w_row_1_3 s
  | exact dps48_w_row_2_0 s
  | exact dps48_w_row_2_1 s
  | exact dps48_w_row_2_2 s
  | exact dps48_w_row_2_3 s
  | exact dps48_w_row_3_0 s
  | exact dps48_w_row_3_1 s
  | exact dps48_w_row_3_2 s
  | exact dps48_w_row_3_3 s

end Brent.Paper2
