import Brent.Paper2.Nonlinear.SourceEvenDet
import Brent.Paper2.Nonlinear.SourceResolvent
import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.Nonlinear.DonorCompatibility

/-! Actual determinant balance of the even donor operators. The
odd donor intertwiner supplies equality of the two determinant blocks.
Its nonzero block determinant is an explicit regular-domain condition,
rather than an assumed characteristic polynomial identity. -/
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

def blockAt (A : M8 (K:=K)) (g h : Fin 2) : M4 (K:=K) :=
  fun i j => A (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

theorem off_zero (A : M8 (K:=K)) (hA : even A) (g h : Fin 2) (hgh : g≠h) :
    blockAt A g h=0 := by
  ext i j
  unfold blockAt
  apply hA
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;> simp_all [Fin.ofNat]

theorem blockAt_mul (A B : M8 (K:=K)) (g h : Fin 2) :
    blockAt (A*B) g h=
      blockAt A g 0*blockAt B 0 h+blockAt A g 1*blockAt B 1 h := by
  ext i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [blockAt,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ,Fin.ofNat] <;> ring

theorem block_mul (A B : M8 (K:=K)) (hA : even A) (g : Fin 2) :
    block (A*B) g=block A g*block B g := by
  change blockAt (A*B) g g=blockAt A g g*blockAt B g g
  rw [blockAt_mul]
  fin_cases g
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
    norm_num [block,D,graded,Fin.ofNat] at hh ⊢

theorem block_receiver (b : Base K) (h : Fin 4) (hh : h.val<2) :
    block (R b h) 0=receiver b h ∧ block (R b h) 1=receiver (flip b) h := by
  constructor <;> ext i j <;>
    fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [block,R,graded,Fin.ofNat] at hh ⊢

def balanced (A : M8 (K:=K)) : Prop := (block A 0).det=(block A 1).det

theorem balanced_mul (A B : M8 (K:=K)) (hA : even A)
    (h1 : balanced A) (h2 : balanced B) : balanced (A*B) := by
  unfold balanced at *
  rw [block_mul A B hA 0,block_mul A B hA 1,Matrix.det_mul,Matrix.det_mul,h1,h2]

/-- An actual nonzero off-diagonal intertwiner block proves the
determinant equality by cancellation over the full field. -/
theorem balanced_intertwiner (A N : M8 (K:=K)) (hA : even A)
    (hN : (blockAt N 0 1).det≠0) (hc : Commute A N) : balanced A := by
  have hw := congrArg (fun M : M8 => blockAt M 0 1) hc.eq
  rw [blockAt_mul,blockAt_mul,off_zero A hA 0 1 (by decide),
    zero_mul,mul_zero,add_zero,zero_add] at hw
  have hd := congrArg Matrix.det hw
  rw [Matrix.det_mul,Matrix.det_mul] at hd
  unfold balanced
  change (blockAt A 0 0).det=(blockAt A 1 1).det
  exact mul_right_cancel₀ hN (hd.trans (mul_comm _ _))

def intertwiner (b : GraphBase K) : M8 (K:=K) :=
  D b.physical 2*inv (D b.physical 1)

theorem donorRefUnit (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) : (D b.physical 1).det≠0 := by
  have h := congrArg Matrix.det (DonorAlgebra.reference_right b.physical u hδ)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact zero_ne_one h

theorem even_X (b : GraphBase K) (hd : (D b.physical 1).det≠0) : even (X b) := by
  rw [X,cache_eq]
  exact even_mul (donor_even _ 0 (by decide)) (even_inv (donor_even _ 1 (by decide)) hd)

theorem even_Q (b : GraphBase K) (hd : (D b.physical 1).det≠0) : even (Q b) := by
  rw [Q,cache_eq]
  exact even_sub (even_sub (even_mul (even_X b hd) (even_X b hd))
    (even_smul _ (even_X b hd))) (even_smul _ even_one)

theorem even_S (s : Source K) (v : Input K) (hd : (D s.base.physical 1).det≠0) :
    even (S s v) := by
  rw [S,cache_eq]
  exact even_add (even_Q s.base hd)
    (even_smul _ (even_sub (even_smul _ even_one) (even_smul _ (even_X s.base hd))))

theorem X_commutes (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) : Commute (intertwiner b) (X b) := by
  rw [intertwiner,X,cache_eq]
  exact DonorAlgebra.physical_commutes b.physical u hδ 2 0

theorem Q_commutes (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) : Commute (intertwiner b) (Q b) := by
  have h := X_commutes b u hδ
  rw [Q,cache_eq]
  exact ((h.mul_right h).sub_right (commute_smul _ _ _ h)).sub_right
    (commute_smul _ _ _ (commute_one _))

theorem S_commutes (s : Source K) (v : Input K) (u : UnitOpen s.base.physical)
    (hδ : DonorAlgebra.delta s.base.physical≠0) :
    Commute (intertwiner s.base) (S s v) := by
  rw [S,cache_eq]
  exact (Q_commutes s.base u hδ).add_right
    (commute_smul _ _ _ ((commute_smul _ _ _ (commute_one _)).sub_right
      (commute_smul _ _ _ (X_commutes s.base u hδ))))

theorem balanced_Q (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hN : (blockAt (intertwiner b) 0 1).det≠0) : balanced (Q b) :=
  balanced_intertwiner _ _ (even_Q b (donorRefUnit b u hδ)) hN (Q_commutes b u hδ).symm

theorem balanced_S (s : Source K) (v : Input K) (u : UnitOpen s.base.physical)
    (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hN : (blockAt (intertwiner s.base) 0 1).det≠0) : balanced (S s v) :=
  balanced_intertwiner _ _ (even_S s v (donorRefUnit s.base u hδ)) hN
    (S_commutes s v u hδ).symm

theorem balanced_donor_pencil (b : Base K) (u : UnitOpen b) (x y : K) :
    balanced (x • D b 0+y • D b 1) := by
  unfold balanced
  rw [block_add,block_add,block_smul,block_smul,block_smul,block_smul,
    (block_donor b 0 (by decide)).1,(block_donor b 0 (by decide)).2,
    (block_donor b 1 (by decide)).1,(block_donor b 1 (by decide)).2]
  exact SourceEvenDet.donor_pencil b u x y

theorem balanced_receiver_pencil (b : Base K) (u : UnitOpen b) (x y : K) :
    balanced (x • R b 0+y • R b 1) := by
  unfold balanced
  rw [block_add,block_add,block_smul,block_smul,block_smul,block_smul,
    (block_receiver b 0 (by decide)).1,(block_receiver b 0 (by decide)).2,
    (block_receiver b 1 (by decide)).1,(block_receiver b 1 (by decide)).2]
  simpa [receiver,pair,SourceEvenDet.recvRaw,smul_smul,add_comm] using
    SourceEvenDet.receiver_raw_pencil b u (y*(-b.A⁻¹)) x

end Brent.Paper2.Nonlinear.Receiving.CubicBalance
