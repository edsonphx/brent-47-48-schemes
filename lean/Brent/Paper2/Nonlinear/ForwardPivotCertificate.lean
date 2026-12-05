import Brent.Paper2.Nonlinear.CrossRuling
import Brent.Paper2.Nonlinear.CrossFirstMinorBinding
import Brent.Paper2.Nonlinear.CrossFirstLowerMinorBinding
import Brent.Paper2.Nonlinear.CrossSecondMinorBinding
import Brent.Paper2.Nonlinear.CrossSecondLowerMinorBinding

/-! development contributor: forward Schur elimination as an exact rank certificate.
The only computational obligation is that the successive pivots of
the actual row-reordered minor are nonzero. No inverse matrix or
quadratic collection of inverse-product entries needs to be checked.
Exact source-to-table bindings are reused before elimination, so the
physical inverse and projector construction is not reduced again.
The soundness proof does not trust the row ordering or the arithmetic
generator. The caller's original row identities imply the reordered
row identities even if the order were not a permutation. -/
namespace Brent.Paper2.Nonlinear.ForwardPivotCertificate
open scoped BigOperators

section Checker
variable {F : Type*} [Field F] [DecidableEq F]

def cached {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  let a := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => M i j
  fun i j => (a.getD i.val #[]).getD j.val 0

theorem cached_eq {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    cached M = M := by
  ext i j
  simp [cached, Array.getD, Fin.isLt]

def schur {n : Nat} (M : Matrix (Fin (n+1)) (Fin (n+1)) F) :
    Matrix (Fin n) (Fin n) F :=
  fun i j => M i.succ j.succ - (M i.succ 0 / M 0 0) * M 0 j.succ

/-- Forward elimination with an explicitly cached remaining matrix.
Only the smaller Schur complement is passed to the next step. -/
def pivotCheck : (n : Nat) → Matrix (Fin n) (Fin n) F → Bool
  | 0, _ => true
  | n+1, M =>
    let A := cached M
    if A 0 0 = 0 then false else pivotCheck n (schur A)

theorem tail_equation {n : Nat} (M : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (v : Fin (n+1) → F) (h : M.mulVec v = 0) (i : Fin (n+1)) :
    (∑ j : Fin n, M i j.succ * v j.succ) = -(M i 0 * v 0) := by
  have hi := congrFun h i
  change (∑ j : Fin (n+1), M i j * v j) = 0 at hi
  rw [Fin.sum_univ_succ] at hi
  linear_combination hi

theorem schur_kernel {n : Nat} (M : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hp : M 0 0 ≠ 0) (v : Fin (n+1) → F) (h : M.mulVec v = 0) :
    (schur M).mulVec (fun j => v j.succ) = 0 := by
  funext i
  change (∑ j : Fin n, schur M i j * v j.succ) = 0
  simp only [schur, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [tail_equation M v h i.succ, tail_equation M v h 0]
  field_simp [hp] <;> ring

/-- Every accepted pivot sequence proves the actual matrix has zero
kernel, by eliminating the head coordinate and inducting on the tail. -/
theorem pivotCheck_sound (n : Nat) (M : Matrix (Fin n) (Fin n) F)
    (hc : pivotCheck n M = true) (v : Fin n → F) (hv : M.mulVec v = 0) :
    v = 0 := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [pivotCheck, cached_eq] at hc
    by_cases hp : M 0 0 = 0
    · simp [hp] at hc
    · simp only [if_neg hp] at hc
      have ht := ih (schur M) hc (fun j => v j.succ)
        (schur_kernel M hp v hv)
      have hz (j : Fin n) : v j.succ = 0 := congrFun ht j
      have hs : (∑ j : Fin n, M 0 j.succ * v j.succ) = 0 := by simp [hz]
      have he := tail_equation M v hv 0
      rw [hs] at he
      have hm : M 0 0 * v 0 = 0 := by linear_combination he
      have hhead := (mul_eq_zero.mp hm).resolve_left hp
      funext i
      exact Fin.cases hhead hz i

/-- Soundness for any chosen rows of a rectangular operator. -/
theorem selected_kernel {m n : Nat} (M : Matrix (Fin m) (Fin n) F)
    (rows : Fin n → Fin m)
    (hc : pivotCheck n (M.submatrix rows id) = true)
    (v : Fin n → F) (hv : M.mulVec v = 0) : v = 0 := by
  apply pivotCheck_sound n (M.submatrix rows id) hc v
  funext i
  exact congrFun hv (rows i)

end Checker

section Cross
open CrossRuling (F M)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

/-- Row order discovered by independent exact elimination for block 00.
It is data, not a trusted rank receipt. -/
def order00 : Fin 160 → Fin 160 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,36,37,38,39,56,57,58,59,16,17,76,77,96,97,100,101,18,19,98,102,103,79,104,105,106,107,108,109,110,111,112,113,99,78,114,116,117,115,118,119,120,121,122,123,124,125,126,128,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,127,129,130,131,148,149,150,151,152,153,154,155,156,157,158,159]

def order01 : Fin 160 → Fin 160 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,36,37,38,39,56,57,58,59,16,17,76,77,96,97,100,101,18,19,98,102,103,79,104,105,106,107,108,109,110,111,112,113,99,78,114,116,117,115,118,119,120,121,122,123,124,125,126,127,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,128,129,130,131,148,149,150,151,152,153,154,155,156,157,158,159]

def crossRows (o g : Fin 2) : Fin 160 → Fin 1008 :=
  CrossRuling.selected ∘ (if o = 0 ∧ g = 0 then order00 else order01)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cross_pivot_check00 :
    pivotCheck 160 ((CrossRuling.operator 0 0).submatrix (crossRows 0 0) id) = true := by
  change pivotCheck 160 ((CrossRuling.minor 0 0).submatrix order00 id) = true
  rw [CrossFirstPackedWitness.minor_eq_table]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cross_pivot_check01 :
    pivotCheck 160 ((CrossRuling.operator 0 1).submatrix (crossRows 0 1) id) = true := by
  change pivotCheck 160 ((CrossRuling.minor 0 1).submatrix order01 id) = true
  rw [CrossFirstLowerPackedWitness.minor_eq_table]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cross_pivot_check10 :
    pivotCheck 160 ((CrossRuling.operator 1 0).submatrix (crossRows 1 0) id) = true := by
  change pivotCheck 160 ((CrossRuling.minor 1 0).submatrix order01 id) = true
  rw [CrossSecondPackedWitness.minor_eq_table]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cross_pivot_check11 :
    pivotCheck 160 ((CrossRuling.operator 1 1).submatrix (crossRows 1 1) id) = true := by
  change pivotCheck 160 ((CrossRuling.minor 1 1).submatrix order01 id) = true
  rw [CrossSecondLowerPackedWitness.minor_eq_table]
  decide +kernel

/-- Drop-in alternative to CrossRuling.kernel_zero. Unlike the original
proof, this module does not import any of the four inverse certificates. -/
theorem cross_kernel_zero (o g : Fin 2) (v : Fin 160 → F)
    (hv : (CrossRuling.operator o g).mulVec v = 0) : v = 0 := by
  apply selected_kernel (CrossRuling.operator o g) (crossRows o g) _ v hv
  fin_cases o <;> fin_cases g
  · exact cross_pivot_check00
  · exact cross_pivot_check01
  · exact cross_pivot_check10
  · exact cross_pivot_check11

end Cross
end Brent.Paper2.Nonlinear.ForwardPivotCertificate
