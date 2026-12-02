import Brent.Paper2.Nonlinear.DonorIntertwinerData
import Brent.Paper2.Nonlinear.DonorCompatibility
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The original even-block algebra, separated from the donor commutation
certificates so that physical affine binding uses only its actual prerequisites. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicBalance
open PhysicalSource
open DonorCompatibility (commute_smul commute_inverse commute_one)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def even (A : M8 (K:=K)) : Prop :=
  ∀ i j : Fin 8, i.val/4≠j.val/4 → A i j=0

def sign (i : Fin 8) : K := if i.val<4 then 1 else -1
def parityMatrix : M8 (K:=K) := Matrix.diagonal sign

theorem even_commute (A : M8 (K:=K)) :
    even A ↔ Commute parityMatrix A := by
  constructor
  · intro h
    show parityMatrix*A=A*parityMatrix
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    by_cases hs : i.val/4=j.val/4
    · have he : (i.val<4)=(j.val<4) := by
        apply propext
        omega
      simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,he,mul_comm]
    · simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,h i j hs]
  · intro h i j hij
    have he := congrArg (fun M : M8 => M i j) h.eq
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : i.val<4 <;> by_cases h2 : j.val<4
    · omega
    · simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2] at he
      linear_combination he / 2
    · simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2] at he
      linear_combination -he / 2
    · omega

theorem even_one : even (1 : M8 (K:=K)) :=
  (even_commute _).mpr (commute_one _)

theorem even_add {A B : M8 (K:=K)} (hA : even A) (hB : even B) :
    even (A+B) :=
  (even_commute _).mpr (((even_commute _).mp hA).add_right ((even_commute _).mp hB))

theorem even_sub {A B : M8 (K:=K)} (hA : even A) (hB : even B) :
    even (A-B) :=
  (even_commute _).mpr (((even_commute _).mp hA).sub_right ((even_commute _).mp hB))

theorem even_smul {A : M8 (K:=K)} (c : K) (hA : even A) :
    even (c • A) :=
  (even_commute _).mpr (commute_smul _ _ c ((even_commute _).mp hA))

theorem even_mul {A B : M8 (K:=K)} (hA : even A) (hB : even B) :
    even (A*B) :=
  (even_commute _).mpr (((even_commute _).mp hA).mul_right ((even_commute _).mp hB))

theorem even_inv {A : M8 (K:=K)} (hA : even A) (hu : A.det≠0) :
    even (inv A) :=
  (even_commute _).mpr (commute_inverse _ _ hu ((even_commute _).mp hA))

theorem off_zero (A : M8 (K:=K)) (hA : even A) (g h : Fin 2) (hgh : g≠h) :
    blockAt A g h=0 := by
  ext i j
  unfold blockAt
  apply hA
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;> simp_all [Fin.ofNat]

theorem blockAt_mul (A B : M8 (K:=K)) (g h : Fin 2) :
    blockAt (A*B) g h=
      blockAt A g 0*blockAt B 0 h+blockAt A g 1*blockAt B 1 h := by
  have hzero (k : Fin 4) :
      Fin.ofNat 8 (4 * (0 : Fin 2).val + k.val) = Fin.castAdd 4 k := by
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_castAdd, Fin.val_zero, Nat.mul_zero, Nat.zero_add]
    apply Nat.mod_eq_of_lt
    have := k.isLt
    omega
  have hone (k : Fin 4) :
      Fin.ofNat 8 (4 * (1 : Fin 2).val + k.val) = Fin.natAdd 4 k := by
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_natAdd, Fin.val_one, Nat.mul_one]
    apply Nat.mod_eq_of_lt
    have := k.isLt
    omega
  ext i j
  simp only [blockAt, Matrix.mul_apply, Matrix.add_apply, hzero, hone]
  exact Fin.sum_univ_add (a := 4) (b := 4) _

theorem block_mul (A B : M8 (K:=K)) (hA : even A) (g : Fin 2) :
    block (A*B) g=block A g*block B g := by
  change blockAt (A*B) g g=blockAt A g g*blockAt B g g
  rw [blockAt_mul]
  have hg : g = 0 ∨ g = 1 := by omega
  rcases hg with rfl | rfl
  · rw [off_zero A hA 0 1 (by decide),zero_mul,add_zero]
  · rw [off_zero A hA 1 0 (by decide),zero_mul,zero_add]

theorem block_add (A B : M8 (K:=K)) (g : Fin 2) :
    block (A+B) g=block A g+block B g := rfl
theorem block_sub (A B : M8 (K:=K)) (g : Fin 2) :
    block (A-B) g=block A g-block B g := rfl
theorem block_smul (a : K) (A : M8 (K:=K)) (g : Fin 2) :
    block (a • A) g=a • block A g := rfl

theorem block_one (g : Fin 2) : block (1 : M8 (K:=K)) g=1 := by
  ext i j
  fin_cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [block,Matrix.one_apply,Fin.ofNat]

theorem donor_even (b : Base K) (h : Fin 4) (hh : h.val<2) : even (D b h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [D,graded,hp]

theorem receiver_even (b : Base K) (h : Fin 4) (hh : h.val<2) : even (R b h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [R,graded,hp]

theorem block_donor (b : Base K) (h : Fin 4) (hh : h.val<2) :
    block (D b h) 0=donor b h ∧ block (D b h) 1=donor (flip b) h := by
  constructor <;> ext i j <;>
    fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [block,D,graded,Fin.ofNat] at *

theorem block_receiver (b : Base K) (h : Fin 4) (hh : h.val<2) :
    block (R b h) 0=receiver b h ∧ block (R b h) 1=receiver (flip b) h := by
  constructor <;> ext i j <;>
    fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [block,R,graded,Fin.ofNat] at *

/-- The original total inverse preserves the physical parity blocks,
including at singular matrices. -/
theorem even_inv_total {A : M8 (K:=K)} (hA : even A) : even (inv A) :=
  (even_commute _).mpr
    (DonorCompatibility.commute_inverse_total _ _ ((even_commute _).mp hA))

end Brent.Paper2.Nonlinear.Receiving.CubicBalance
