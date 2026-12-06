import Brent.Paper2.Early.FamilyDegeneration.Coefficient
import Brent.Paper2.Early.RationalFamilies.Chart1Data

/-! Actual first-chart rationalization and full summand involution.
The factor cross-products are checked coefficientwise on the original
tables. No division by a coordinate pivot occurs. -/
namespace Brent.Paper2.Early.FamilyDegeneration.ChartInvolution
open Brent.Paper2.Early.RationalFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def swapTerm (s : Fin 48) : Fin 48 :=
  if s = 11 then 31 else if s = 31 then 11 else
  if s = 18 then 21 else if s = 21 then 18 else s

theorem swapTerm_involution (s : Fin 48) : swapTerm (swapTerm s) = s := by
  fin_cases s <;> decide +kernel

def termPermutation : Equiv (Fin 48) (Fin 48) where
  toFun := swapTerm
  invFun := swapTerm
  left_inv := swapTerm_involution
  right_inv := swapTerm_involution

def active (s : Fin 48) : Bool :=
  decide (s = 11 ∨ s = 18 ∨ s = 21 ∨ s = 31)

def negative (s : Fin 48) : Bool := decide (s = 11 ∨ s = 31)

def sign (s : Fin 48) : ℤ := if negative s then -1 else 1

def weightNum (s : Fin 48) (m : Fin 3) : Coeffs :=
  if active s then
    if m = 0 then [2,1] else if m = 1 then [sign s] else [0,sign s]
  else [1]

def weightDen (s : Fin 48) (m : Fin 3) : Coeffs :=
  if active s then
    if m = 0 then [0,1] else if m = 1 then [1] else [2,1]
  else [1]

def reflect : Coeffs → Coeffs
  | [] => []
  | c :: p => add [c] (mul [-2,-1] (reflect p))

theorem reflect_eval {K : Type*} [CommRing K] (h : K) (p : Coeffs) :
    eval h (reflect p) = eval (-2-h) p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [reflect, eval_add, eval_mul, ih, eval, Int.cast_neg, Int.cast_ofNat,
      Int.cast_one, mul_zero, add_zero]
    ring

def family := Brent.Paper2.Early.RationalFamilies.Chart1.family

def check (s : Fin 48) (m : Fin 3) (a : Entry) : Bool :=
  equalCheck
    (mul (mul (reflect (factor family m a s)) family.den) (weightDen s m))
    (mul (mul (factor family m a (swapTerm s)) (reflect family.den)) (weightNum s m))

private theorem check_0_0 (a : Entry) : check 0 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_1 (a : Entry) : check 1 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_2 (a : Entry) : check 2 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_3 (a : Entry) : check 3 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_4 (a : Entry) : check 4 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_5 (a : Entry) : check 5 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_6 (a : Entry) : check 6 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_7 (a : Entry) : check 7 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_8 (a : Entry) : check 8 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_9 (a : Entry) : check 9 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_10 (a : Entry) : check 10 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_11 (a : Entry) : check 11 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_12 (a : Entry) : check 12 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_13 (a : Entry) : check 13 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_14 (a : Entry) : check 14 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_15 (a : Entry) : check 15 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_16 (a : Entry) : check 16 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_17 (a : Entry) : check 17 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_18 (a : Entry) : check 18 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_19 (a : Entry) : check 19 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_20 (a : Entry) : check 20 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_21 (a : Entry) : check 21 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_22 (a : Entry) : check 22 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_23 (a : Entry) : check 23 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_24 (a : Entry) : check 24 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_25 (a : Entry) : check 25 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_26 (a : Entry) : check 26 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_27 (a : Entry) : check 27 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_28 (a : Entry) : check 28 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_29 (a : Entry) : check 29 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_30 (a : Entry) : check 30 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_31 (a : Entry) : check 31 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_32 (a : Entry) : check 32 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_33 (a : Entry) : check 33 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_34 (a : Entry) : check 34 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_35 (a : Entry) : check 35 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_36 (a : Entry) : check 36 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_37 (a : Entry) : check 37 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_38 (a : Entry) : check 38 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_39 (a : Entry) : check 39 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_40 (a : Entry) : check 40 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_41 (a : Entry) : check 41 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_42 (a : Entry) : check 42 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_43 (a : Entry) : check 43 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_44 (a : Entry) : check 44 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_45 (a : Entry) : check 45 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_46 (a : Entry) : check 46 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_0_47 (a : Entry) : check 47 0 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_0 (a : Entry) : check 0 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_1 (a : Entry) : check 1 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_2 (a : Entry) : check 2 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_3 (a : Entry) : check 3 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_4 (a : Entry) : check 4 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_5 (a : Entry) : check 5 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_6 (a : Entry) : check 6 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_7 (a : Entry) : check 7 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_8 (a : Entry) : check 8 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_9 (a : Entry) : check 9 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_10 (a : Entry) : check 10 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_11 (a : Entry) : check 11 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_12 (a : Entry) : check 12 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_13 (a : Entry) : check 13 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_14 (a : Entry) : check 14 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_15 (a : Entry) : check 15 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_16 (a : Entry) : check 16 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_17 (a : Entry) : check 17 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_18 (a : Entry) : check 18 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_19 (a : Entry) : check 19 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_20 (a : Entry) : check 20 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_21 (a : Entry) : check 21 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_22 (a : Entry) : check 22 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_23 (a : Entry) : check 23 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_24 (a : Entry) : check 24 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_25 (a : Entry) : check 25 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_26 (a : Entry) : check 26 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_27 (a : Entry) : check 27 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_28 (a : Entry) : check 28 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_29 (a : Entry) : check 29 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_30 (a : Entry) : check 30 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_31 (a : Entry) : check 31 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_32 (a : Entry) : check 32 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_33 (a : Entry) : check 33 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_34 (a : Entry) : check 34 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_35 (a : Entry) : check 35 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_36 (a : Entry) : check 36 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_37 (a : Entry) : check 37 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_38 (a : Entry) : check 38 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_39 (a : Entry) : check 39 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_40 (a : Entry) : check 40 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_41 (a : Entry) : check 41 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_42 (a : Entry) : check 42 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_43 (a : Entry) : check 43 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_44 (a : Entry) : check 44 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_45 (a : Entry) : check 45 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_46 (a : Entry) : check 46 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_1_47 (a : Entry) : check 47 1 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_0 (a : Entry) : check 0 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_1 (a : Entry) : check 1 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_2 (a : Entry) : check 2 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_3 (a : Entry) : check 3 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_4 (a : Entry) : check 4 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_5 (a : Entry) : check 5 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_6 (a : Entry) : check 6 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_7 (a : Entry) : check 7 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_8 (a : Entry) : check 8 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_9 (a : Entry) : check 9 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_10 (a : Entry) : check 10 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_11 (a : Entry) : check 11 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_12 (a : Entry) : check 12 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_13 (a : Entry) : check 13 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_14 (a : Entry) : check 14 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_15 (a : Entry) : check 15 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_16 (a : Entry) : check 16 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_17 (a : Entry) : check 17 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_18 (a : Entry) : check 18 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_19 (a : Entry) : check 19 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_20 (a : Entry) : check 20 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_21 (a : Entry) : check 21 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_22 (a : Entry) : check 22 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_23 (a : Entry) : check 23 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_24 (a : Entry) : check 24 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_25 (a : Entry) : check 25 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_26 (a : Entry) : check 26 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_27 (a : Entry) : check 27 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_28 (a : Entry) : check 28 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_29 (a : Entry) : check 29 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_30 (a : Entry) : check 30 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_31 (a : Entry) : check 31 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_32 (a : Entry) : check 32 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_33 (a : Entry) : check 33 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_34 (a : Entry) : check 34 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_35 (a : Entry) : check 35 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_36 (a : Entry) : check 36 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_37 (a : Entry) : check 37 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_38 (a : Entry) : check 38 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_39 (a : Entry) : check 39 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_40 (a : Entry) : check 40 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_41 (a : Entry) : check 41 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_42 (a : Entry) : check 42 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_43 (a : Entry) : check 43 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_44 (a : Entry) : check 44 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_45 (a : Entry) : check 45 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_46 (a : Entry) : check 46 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel
private theorem check_2_47 (a : Entry) : check 47 2 a = true := by
  rcases a with ⟨j,k⟩
  fin_cases j <;> fin_cases k <;> decide +kernel

private theorem checks0 (s : Fin 48) (a : Entry) : check s 0 a = true := by
  revert a
  fin_cases s
  · exact check_0_0
  · exact check_0_1
  · exact check_0_2
  · exact check_0_3
  · exact check_0_4
  · exact check_0_5
  · exact check_0_6
  · exact check_0_7
  · exact check_0_8
  · exact check_0_9
  · exact check_0_10
  · exact check_0_11
  · exact check_0_12
  · exact check_0_13
  · exact check_0_14
  · exact check_0_15
  · exact check_0_16
  · exact check_0_17
  · exact check_0_18
  · exact check_0_19
  · exact check_0_20
  · exact check_0_21
  · exact check_0_22
  · exact check_0_23
  · exact check_0_24
  · exact check_0_25
  · exact check_0_26
  · exact check_0_27
  · exact check_0_28
  · exact check_0_29
  · exact check_0_30
  · exact check_0_31
  · exact check_0_32
  · exact check_0_33
  · exact check_0_34
  · exact check_0_35
  · exact check_0_36
  · exact check_0_37
  · exact check_0_38
  · exact check_0_39
  · exact check_0_40
  · exact check_0_41
  · exact check_0_42
  · exact check_0_43
  · exact check_0_44
  · exact check_0_45
  · exact check_0_46
  · exact check_0_47

private theorem checks1 (s : Fin 48) (a : Entry) : check s 1 a = true := by
  revert a
  fin_cases s
  · exact check_1_0
  · exact check_1_1
  · exact check_1_2
  · exact check_1_3
  · exact check_1_4
  · exact check_1_5
  · exact check_1_6
  · exact check_1_7
  · exact check_1_8
  · exact check_1_9
  · exact check_1_10
  · exact check_1_11
  · exact check_1_12
  · exact check_1_13
  · exact check_1_14
  · exact check_1_15
  · exact check_1_16
  · exact check_1_17
  · exact check_1_18
  · exact check_1_19
  · exact check_1_20
  · exact check_1_21
  · exact check_1_22
  · exact check_1_23
  · exact check_1_24
  · exact check_1_25
  · exact check_1_26
  · exact check_1_27
  · exact check_1_28
  · exact check_1_29
  · exact check_1_30
  · exact check_1_31
  · exact check_1_32
  · exact check_1_33
  · exact check_1_34
  · exact check_1_35
  · exact check_1_36
  · exact check_1_37
  · exact check_1_38
  · exact check_1_39
  · exact check_1_40
  · exact check_1_41
  · exact check_1_42
  · exact check_1_43
  · exact check_1_44
  · exact check_1_45
  · exact check_1_46
  · exact check_1_47

private theorem checks2 (s : Fin 48) (a : Entry) : check s 2 a = true := by
  revert a
  fin_cases s
  · exact check_2_0
  · exact check_2_1
  · exact check_2_2
  · exact check_2_3
  · exact check_2_4
  · exact check_2_5
  · exact check_2_6
  · exact check_2_7
  · exact check_2_8
  · exact check_2_9
  · exact check_2_10
  · exact check_2_11
  · exact check_2_12
  · exact check_2_13
  · exact check_2_14
  · exact check_2_15
  · exact check_2_16
  · exact check_2_17
  · exact check_2_18
  · exact check_2_19
  · exact check_2_20
  · exact check_2_21
  · exact check_2_22
  · exact check_2_23
  · exact check_2_24
  · exact check_2_25
  · exact check_2_26
  · exact check_2_27
  · exact check_2_28
  · exact check_2_29
  · exact check_2_30
  · exact check_2_31
  · exact check_2_32
  · exact check_2_33
  · exact check_2_34
  · exact check_2_35
  · exact check_2_36
  · exact check_2_37
  · exact check_2_38
  · exact check_2_39
  · exact check_2_40
  · exact check_2_41
  · exact check_2_42
  · exact check_2_43
  · exact check_2_44
  · exact check_2_45
  · exact check_2_46
  · exact check_2_47

theorem checks (s : Fin 48) (m : Fin 3) (a : Entry) : check s m a = true := by
  fin_cases m
  · exact checks0 s a
  · exact checks1 s a
  · exact checks2 s a

section
variable {K : Type*} [Field K] [CharZero K]

theorem denominator (h : K) : eval h family.den = 16*(h+1)^2*(h+2) := by
  change eval h [32,80,64,16] = _
  simp [eval] <;> ring

theorem denominator_reflected (h : K) : eval (-2-h) family.den = -16*h*(h+1)^2 := by
  rw [denominator]
  ring

theorem denominator_open (h : K) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0) :
    eval h family.den ≠ 0 := by
  rw [denominator]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) h2

theorem denominator_reflected_open (h : K) (h0 : h ≠ 0) (h1 : h+1 ≠ 0) :
    eval (-2-h) family.den ≠ 0 := by
  rw [denominator_reflected]
  exact mul_ne_zero (mul_ne_zero (by norm_num) h0) (pow_ne_zero _ h1)

def weight (h : K) (s : Fin 48) (m : Fin 3) : K :=
  eval h (weightNum s m) / eval h (weightDen s m)

theorem weightDen_ne (h : K) (h0 : h ≠ 0) (h2 : h+2 ≠ 0)
    (s : Fin 48) (m : Fin 3) : eval h (weightDen s m) ≠ 0 := by
  fin_cases m <;> by_cases hs : active s = true <;>
    simp [weightDen, hs, eval, h0, add_comm, h2]

theorem weight_product (h : K) (h0 : h ≠ 0) (h2 : h+2 ≠ 0) (s : Fin 48) :
    weight h s 0 * weight h s 1 * weight h s 2 = 1 := by
  by_cases ha : active s = true <;> by_cases hb : negative s = true <;>
    simp [weight, weightNum, weightDen, ha, hb, sign, eval] <;>
    field_simp [h0, h2, add_comm] <;> ring

def coord (h : K) (s : Fin 48) (m : Fin 3) (a : Entry) : K :=
  eval h (factor family m a s) / eval h family.den

theorem factor_reflect (h : K) (h0 : h ≠ 0) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0)
    (s : Fin 48) (m : Fin 3) (a : Entry) :
    coord (-2-h) s m a = weight h s m * coord h (swapTerm s) m a := by
  have he := equal_sound h _ _ (checks s m a)
  change eval h (mul (mul (reflect (factor family m a s)) family.den)
    (weightDen s m)) = eval h (mul (mul (factor family m a (swapTerm s))
      (reflect family.den)) (weightNum s m)) at he
  simp only [eval_mul, reflect_eval] at he
  have hd := denominator_open h h1 h2
  have hr := denominator_reflected_open h h0 h1
  have hw := weightDen_ne h h0 h2 s m
  unfold coord weight
  field_simp [hd, hr, hw] <;> linear_combination he

theorem summand_reflect (h : K) (h0 : h ≠ 0) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0)
    (s : Fin 48) (a b c : Entry) :
    (point family (-2-h)).u s a * (point family (-2-h)).v s b *
      (point family (-2-h)).w s c =
    (point family h).u (swapTerm s) a * (point family h).v (swapTerm s) b *
      (point family h).w (swapTerm s) c := by
  change coord (-2-h) s 0 a * coord (-2-h) s 1 b * coord (-2-h) s 2 c =
    coord h (swapTerm s) 0 a * coord h (swapTerm s) 1 b * coord h (swapTerm s) 2 c
  rw [factor_reflect h h0 h1 h2, factor_reflect h h0 h1 h2, factor_reflect h h0 h1 h2]
  calc
    _ = (weight h s 0 * weight h s 1 * weight h s 2) *
      (coord h (swapTerm s) 0 a * coord h (swapTerm s) 1 b *
       coord h (swapTerm s) 2 c) := by ring
    _ = _ := by rw [weight_product h h0 h2, one_mul]

/-- The paper uses the raw scale-16 chart coordinates Y and T. -/
def Y (h : K) : K := 16 * (point family h).w 3 (0,0)
def T (h : K) : K := 16 * (point family h).u 18 (3,3)

theorem Y_formula (h : K) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0) :
    Y h = 8*((1+h)^2-1) := by
  unfold Y
  change 16 * (eval h [0,32,96,104,48,8] / eval h family.den) = _
  rw [denominator]
  simp only [eval, Int.cast_zero, Int.cast_ofNat, mul_zero, add_zero, zero_add]
  field_simp [h1, h2] <;> ring

theorem T_formula (h : K) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0) :
    T h = -16*h/((h+1)*(h+2)) := by
  unfold T
  change 16 * (eval h [0,-16,-16] / eval h family.den) = _
  rw [denominator]
  simp only [eval, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, mul_zero, add_zero, zero_add]
  field_simp [h1, h2] <;> ring

theorem rationalization (h : K) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0) :
    T h^2 * Y h^2 + 8*T h^2*Y h - 512*T h*Y h - 4096*T h - 2048*Y h = 0 := by
  rw [Y_formula h h1 h2, T_formula h h1 h2]
  field_simp [h1, h2] <;> ring

theorem Y_reflected (h : K) (h0 : h ≠ 0) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0) :
    Y (-2-h) = Y h := by
  have hr1 : -2-h+1 ≠ 0 := by
    intro e
    apply h1
    linear_combination -e
  have hr2 : -2-h+2 ≠ 0 := by
    intro e
    apply h0
    linear_combination -e
  rw [Y_formula _ hr1 hr2, Y_formula h h1 h2]
  ring

/-- The slice involution is not the complete summand involution. -/
theorem T_inverted (h : K) (h0 : h ≠ 0) (h1 : h+1 ≠ 0) (h2 : h+2 ≠ 0) :
    T (2/h) = T h := by
  have hr1 : 2/h+1 ≠ 0 := by
    intro e
    apply h2
    field_simp [h0] at e
    linear_combination e
  have hr2 : 2/h+2 ≠ 0 := by
    intro e
    apply h1
    field_simp [h0] at e
    linear_combination (1/2:K)*e
  rw [T_formula _ hr1 hr2, T_formula h h1 h2]
  have hprod : (2 + h * 3 + h^2) ≠ 0 := by
    rw [show 2 + h * 3 + h^2 = (h+1)*(h+2) by ring]
    exact mul_ne_zero h1 h2
  field_simp [h0,h1,h2,hr1,hr2,hprod] <;> ring_nf <;>
    field_simp [hprod] <;> ring

theorem reflected_twice (h : K) : -2-(-2-h) = h := by ring
theorem inverted_twice (h : K) (h0 : h ≠ 0) : 2/(2/h) = h := by
  field_simp [h0]

end
end Brent.Paper2.Early.FamilyDegeneration.ChartInvolution
