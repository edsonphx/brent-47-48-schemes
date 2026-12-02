import Brent.Paper2.Nonlinear.ActualMixedCubic

/-! Determinant balance transported through the original reference resolvent.
The donor reference unit is an explicit prerequisite. No intertwiner block
is used to obtain it or to prove the balance of the receiving multiplier. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalResolventBalance
open PhysicalSource CubicBalance ActualCubic ActualPureCubic ActualMixedCubic
open PhysicalReference (refR refU)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem balanced_inverse (A : M8 (K:=K)) (he : even A) (hu : A.det≠0)
    (hb : balanced A) : balanced (inv A) := by
  have h0 := congrArg Matrix.det (ActualAffineInverse.block_right_inv A he hu 0)
  have h1 := congrArg Matrix.det (ActualAffineInverse.block_right_inv A he hu 1)
  rw [Matrix.det_mul,Matrix.det_one] at h0 h1
  unfold balanced at hb ⊢
  rw [hb] at h0
  exact mul_left_cancel₀ (block_det_ne A he hu 1) (h0.trans h1.symm)

/-- Every shifted donor pencil has equal parity-block determinants,
using only the original donor reference unit. -/
theorem shift_balanced (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (x : K) : balanced (shift (X b) x) := by
  have hD : balanced (D b.physical 1) := by
    simpa only [zero_smul,zero_add,one_smul] using
      balanced_donor_pencil b.physical u 0 1
  have hDi := balanced_inverse (D b.physical 1) (donor_even _ 1 (by decide)) hd hD
  have h : shift (X b) x=
      (D b.physical 0+x • D b.physical 1)*inv (D b.physical 1) := by
    simp only [shift,X,cache_eq,Matrix.add_mul,Matrix.smul_mul,inv_right _ hd]
  rw [h]
  exact balanced_mul _ _
    (even_add (donor_even _ 0 (by decide)) (even_smul x (donor_even _ 1 (by decide))))
    (by simpa only [one_smul] using balanced_donor_pencil b.physical u 1 x) hDi

/-- The two-root factorization transfers donor-pencil balance to S. -/
theorem S_balanced_of_factor (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (l m : K) (hS : S s v=shift (X s.base) l*shift (X s.base) m) :
    balanced (S s v) := by
  rw [hS]
  exact balanced_mul _ _ (shift_even s.base hd l)
    (shift_balanced s.base u hd l) (shift_balanced s.base u hd m)

/-- Recover Q from one balanced physical reference direction and two
balanced donor factors. All inverses are certified by their stated units. -/
theorem Q_balanced_of_direction (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (x : K)
    (hx : (shift (X b) x).det≠0)
    (hL : (ActualAffineInverse.Lfull b x).det≠0)
    (hU : balanced (refU b x)) : balanced (Q b) := by
  have hD : balanced (D b.physical 1) := by
    simpa only [zero_smul,zero_add,one_smul] using
      balanced_donor_pencil b.physical u 0 1
  have heU := refU_even b u hd x hL hx
  have heD := even_inv (donor_even b.physical 1 (by decide)) hd
  have hDi := balanced_inverse (D b.physical 1) (donor_even _ 1 (by decide)) hd hD
  have hQ : refU b x*inv (D b.physical 1)*shift (X b) x=Q b := by
    rw [← PhysicalReference.resolvent_binding b u hd x hL hx]
    unfold resolvent
    calc
      _ = Q b*inv (shift (X b) x)*
          (D b.physical 1*inv (D b.physical 1))*shift (X b) x := by noncomm_ring
      _ = Q b := by
        rw [inv_right _ hd,mul_one,mul_assoc,inv_left _ hx,mul_one]
  rw [← hQ]
  exact balanced_mul _ _ (even_mul heU heD)
    (balanced_mul _ _ heU hU hDi) (shift_balanced b u hd x)

theorem multiplier_balanced (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (l m : K) (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hL : (ActualAffineInverse.Lfull s.base l).det≠0)
    (hU : balanced (refU s.base l)) : balanced (L s v) := by
  have hu := S_unit s v l m hS hl hm
  have hQ := Q_balanced_of_direction s.base u hd l hl hL hU
  have hB := S_balanced_of_factor s v u hd l m hS
  rw [L,cache_eq]
  exact balanced_mul _ _ (even_Q s.base hd) hQ
    (balanced_inverse (S s v) (even_S s v hd) hu hB)

/-- The original highest-degree chart direction is balanced without an
intertwiner determinant premise. Its reference balance follows from the
actual common physical Pfaffian, with the donor unit supplied independently. -/
theorem top_balanced (s : Source K) (v : Input K) (l m c d : K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hc : SourceAlternating.cgDen s.base.physical≠0) (hr : s.base.r≠0)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hRl : (ActualAffineInverse.Lfull s.base l).det≠0)
    (hRm : (ActualAffineInverse.Lfull s.base m).det≠0) :
    balanced (c • (-refU s.base l)+d • refU s.base m) := by
  have hu := S_unit s v l m hS hl hm
  have hU := reference_direction_balanced s.base u hd hc hr l hRl
  have hL := multiplier_balanced s v u hd l m hS hl hm hRl hU
  have he : even (L s v) := by
    rw [L,cache_eq]
    exact even_mul (even_Q s.base hd) (even_inv (even_S s v hd) hu)
  rw [← PhysicalReference.resolvent_binding s.base u hd l hRl hl,
    ← PhysicalReference.resolvent_binding s.base u hd m hRm hm,
    ActualCubic.top_pencil s v l m c d hS hl hm hd]
  exact balanced_mul _ _ he hL
    (balanced_donor_pencil s.base.physical u (d-c) (d*l-c*m))

end Brent.Paper2.Nonlinear.Receiving.PhysicalResolventBalance
