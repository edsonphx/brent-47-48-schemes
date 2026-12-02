import Brent.Paper2.Nonlinear.EvenBlockAlgebra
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

/-- Physical parity of the original normalized even operator is
independent of reference regularity. -/
theorem even_X_total (b : GraphBase K) : even (X b) := by
  rw [X,cache_eq]
  exact even_mul (donor_even _ 0 (by decide))
    (even_inv_total (donor_even _ 1 (by decide)))

theorem even_Q_total (b : GraphBase K) : even (Q b) := by
  rw [Q,cache_eq]
  exact even_sub (even_sub (even_mul (even_X_total b) (even_X_total b))
    (even_smul _ (even_X_total b))) (even_smul _ even_one)

theorem even_S_total (s : Source K) (v : Input K) : even (S s v) := by
  rw [S,cache_eq]
  exact even_add (even_Q_total s.base)
    (even_smul _ (even_sub (even_smul _ even_one)
      (even_smul _ (even_X_total s.base))))

/-- The original donor source condition suffices for this commutation;
no reference unit is used or recovered. -/
theorem X_commutes_of_source (b : GraphBase K) (u : UnitOpen b.physical) :
    Commute (intertwiner b) (X b) := by
  rw [intertwiner,X,cache_eq]
  exact DonorAlgebra.physical_commutes_of_source b.physical u 2 0

theorem Q_commutes_of_source (b : GraphBase K) (u : UnitOpen b.physical) :
    Commute (intertwiner b) (Q b) := by
  have h := X_commutes_of_source b u
  rw [Q,cache_eq]
  exact ((h.mul_right h).sub_right (commute_smul _ _ _ h)).sub_right
    (commute_smul _ _ _ (commute_one _))

theorem S_commutes_of_source (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) : Commute (intertwiner s.base) (S s v) := by
  rw [S,cache_eq]
  exact (Q_commutes_of_source s.base u).add_right
    (commute_smul _ _ _ ((commute_smul _ _ _ (commute_one _)).sub_right
      (commute_smul _ _ _ (X_commutes_of_source s.base u))))

/-- The actual nonzero intertwiner block remains the cancellation input
for determinant balance. No independent donor reference unit is required. -/
theorem balanced_Q_of_source (b : GraphBase K) (u : UnitOpen b.physical)
    (hN : (blockAt (intertwiner b) 0 1).det≠0) : balanced (Q b) :=
  balanced_intertwiner _ _ (even_Q_total b) hN (Q_commutes_of_source b u).symm

theorem balanced_S_of_source (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical)
    (hN : (blockAt (intertwiner s.base) 0 1).det≠0) : balanced (S s v) :=
  balanced_intertwiner _ _ (even_S_total s v) hN
    (S_commutes_of_source s v u).symm

end Brent.Paper2.Nonlinear.Receiving.CubicBalance
