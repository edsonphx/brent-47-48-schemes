import Brent.Paper2.Nonlinear.Agent44OddClosureFinal
import Brent.Paper2.Nonlinear.Agent30OddRankDonorUnits

/-! Ring-level finite boundary argument. In particular, the unit
15-minor works without assuming the quadratic algebra is a field.
Only the left inverse pencil is needed: proportionality of the two
odd numerators then proves the odd identity for every middle matrix. -/
namespace Brent.Paper2.Nonlinear.Agent61BoundaryClosure
open scoped BigOperators
open CrossProjectorBinding (vec vec_injective Even8 blockAt8)
open CrossPolynomialOperator (block)
open BoundaryCentralizerRank (minor operator operator_annihilates selected)
noncomputable section
variable {R : Type*} [CommRing R]
abbrev Mat (R : Type*) (n : Nat) := Matrix (Fin n) (Fin n) R

theorem cancel_right_unit {S : Type*} [Monoid S] (a b u : S)
    (hu : IsUnit u) (h : a*u=b*u) : a=b := by
  obtain ⟨v,hv⟩ := hu
  rw [← hv] at h
  have e := congrArg (fun x : S => x*(↑v⁻¹ : S)) h
  simpa only [mul_assoc,Units.mul_inv,mul_one] using e

theorem scalar_of_minor_unit (x a z : Mat R 4)
    (hm : IsUnit (minor x a)) (hx : Commute x z)
    (ha : Commute a z) : z=z 0 0 • (1 : Mat R 4) := by
  let w := z-z 0 0 • (1 : Mat R 4)
  have hw0 : w 0 0=0 := by simp [w,Matrix.sub_apply,Matrix.smul_apply]
  have hcomm (b : Mat R 4) (h : Commute b z) : Commute b w := by
    apply h.sub_right
    show b*(z 0 0 • (1 : Mat R 4))=(z 0 0 • (1 : Mat R 4))*b
    simp [Matrix.mul_smul,Matrix.smul_mul]
  have hv := operator_annihilates x a w (hcomm x hx) (hcomm a ha)
  let v : Fin 15 → R := fun j => vec w j.succ
  have hz : (minor x a).mulVec v=0 := by
    funext i
    have hi := congrFun hv (selected i)
    change (∑ j : Fin 16, operator x a (selected i) j*vec w j)=0 at hi
    rw [Fin.sum_univ_succ] at hi
    have h0 : vec w 0=0 := hw0
    rw [h0,mul_zero,zero_add] at hi
    exact hi
  have hv0 := Closure.mulVec_zero_of_unit_det (minor x a)
    ((Matrix.isUnit_iff_isUnit_det _).mp hm) v hz
  have hflat : vec w=0 := by
    funext i
    refine Fin.cases ?_ (fun j => congrFun hv0 j) i
    exact hw0
  have hw : w=0 := vec_injective (by simpa using hflat)
  exact sub_eq_zero.mp hw

theorem common_scalar_unit (B Y : Mat R 8)
    (he : Even8 B) (hY : IsUnit (blockAt8 Y 0 1))
    (hBY : Commute B Y) (a d : R)
    (h0 : block B 0=a • (1 : Mat R 4))
    (h1 : block B 1=d • (1 : Mat R 4)) :
    B=a • (1 : Mat R 8) := by
  have h := congrArg (fun M : Mat R 8 => blockAt8 M 0 1) hBY.eq
  rw [CrossProjectorBinding.blockAt8_left B Y he,
    CrossProjectorBinding.blockAt8_right Y B he,h0,h1,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one] at h
  have h' : (a • (1 : Mat R 4))*blockAt8 Y 0 1=
      (d • (1 : Mat R 4))*blockAt8 Y 0 1 := by
    simpa only [Matrix.smul_mul,one_mul] using h
  have hsM := cancel_right_unit _ _ _ hY h'
  have hs : a=d := by
    simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using
      congrFun (congrFun hsM 0) 0
  have h1' : block B 1=a • (1 : Mat R 4) := by rw [h1,hs]
  ext i j
  have he' := he i j
  have hh0 := congrFun (congrFun h0 (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  have hh1 := congrFun (congrFun h1' (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  fin_cases i <;> fin_cases j <;>
    norm_num [block,Matrix.smul_apply,Matrix.one_apply,Fin.ofNat] at he' hh0 hh1 ⊢ <;>
    first | exact hh0 | exact hh1 | exact he'

def parity : Mat R 8 := Matrix.diagonal (fun i => if i.val<4 then 1 else -1)

/-- Two is a unit (as it is in any algebra over the source field). -/
theorem even_of_parity (B : Mat R 8) (t : R) (ht : 2*t=1)
    (h : Commute parity B) : Even8 B := by
  intro i j hij
  have he := congrArg (fun M : Mat R 8 => M i j) h.eq
  have hi := i.isLt
  have hj := j.isLt
  have hz (h' : 2*B i j=0) : B i j=0 := by
    calc
      _ = (2*t)*B i j := by rw [ht,one_mul]
      _ = t*(2*B i j) := by ring
      _ = 0 := by rw [h',mul_zero]
  by_cases h1 : i.val<4 <;> by_cases h2 : j.val<4
  · omega
  · simp [parity,Matrix.diagonal_mul,Matrix.mul_diagonal,h1,h2] at he
    apply hz
    linear_combination he
  · simp [parity,Matrix.diagonal_mul,Matrix.mul_diagonal,h1,h2] at he
    apply hz
    linear_combination -he
  · omega

theorem odd_parity (N : Mat R 8)
    (h : ∀ i j : Fin 8, i.val/4=j.val/4 → N i j=0) :
    parity*N= -(N*parity) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  by_cases h1 : i.val<4 <;> by_cases h2 : j.val<4
  · have hs : i.val/4=j.val/4 := by omega
    simp [parity,Matrix.diagonal_mul,Matrix.mul_diagonal,h1,h2,h i j hs]
  · simp [parity,Matrix.diagonal_mul,Matrix.mul_diagonal,h1,h2]
  · simp [parity,Matrix.diagonal_mul,Matrix.mul_diagonal,h1,h2]
  · have hs : i.val/4=j.val/4 := by omega
    simp [parity,Matrix.diagonal_mul,Matrix.mul_diagonal,h1,h2,h i j hs]

/-- No right-pencil inverse is needed. The left cross equations and
the donor ratio determine a scalar multiple of the second numerator. -/
theorem proportional_of_boundary_ratio
    (N0 N1 B X Y A J : Mat R 8)
    (hN : IsUnit N1) (hJ : IsUnit J)
    (hrel : B*N1=N0)
    (hodd0 : parity*N0= -(N0*parity))
    (hodd1 : parity*N1= -(N1*parity))
    (t : R) (ht : 2*t=1)
    (hx : Commute X B) (hy : Commute B Y)
    (heX : Even8 X) (heA : Even8 A)
    (hY : IsUnit (blockAt8 Y 0 1))
    (hc0 : Commute A (N0*J)) (hc1 : Commute A (N1*J))
    (hm : ∀ g : Fin 2, IsUnit (minor (block X g) (block A g))) :
    N0=block B 0 0 0 • N1 := by
  have hp : Commute parity B := by
    show parity*B=B*parity
    apply cancel_right_unit _ _ N1 hN
    calc
      _ = parity*(B*N1) := by noncomm_ring
      _ = -(N0*parity) := by rw [hrel,hodd0]
      _ = B*(-(N1*parity)) := by rw [← hrel]; noncomm_ring
      _ = (B*parity)*N1 := by rw [← hodd1]; noncomm_ring
  have he := even_of_parity B t ht hp
  have ha : Commute A B := by
    show A*B=B*A
    apply cancel_right_unit _ _ (N1*J) (hN.mul hJ)
    calc
      _ = A*((B*N1)*J) := by noncomm_ring
      _ = (N0*J)*A := by rw [hrel,hc0.eq]
      _ = B*((N1*J)*A) := by rw [← hrel]; noncomm_ring
      _ = (B*A)*(N1*J) := by rw [← hc1.eq]; noncomm_ring
  have hb (g : Fin 2) : block B g=block B g 0 0 • (1 : Mat R 4) := by
    apply scalar_of_minor_unit _ _ _ (hm g)
    · show block X g*block B g=block B g*block X g
      have h := congrArg (fun M : Mat R 8 => blockAt8 M g g) hx.eq
      rw [CrossProjectorBinding.blockAt8_left X B heX,
        CrossProjectorBinding.blockAt8_left B X he] at h
      exact h
    · show block A g*block B g=block B g*block A g
      have h := congrArg (fun M : Mat R 8 => blockAt8 M g g) ha.eq
      rw [CrossProjectorBinding.blockAt8_left A B heA,
        CrossProjectorBinding.blockAt8_left B A he] at h
      exact h
  have hs := common_scalar_unit B Y he hY hy _ _ (hb 0) (hb 1)
  calc
    N0 = B*N1 := hrel.symm
    _ = (block B 0 0 0 • (1 : Mat R 8))*N1 :=
      congrArg (fun M : Mat R 8 => M*N1) hs
    _ = _ := by rw [Matrix.smul_mul,one_mul]

theorem odd_of_proportional (N0 N1 J : Mat R 8) (a : R)
    (h : N0=a • N1) : CommutatorIdentities.odd N0 N1 J=0 := by
  unfold CommutatorIdentities.odd
  simp only [h,Matrix.smul_mul,Matrix.mul_smul,sub_self]

/-- The odd commutator of two mixtures of the same two matrices
is their scalar coefficient determinant times the base commutator.
This holds over the entire coefficient ring, including nonreduced
quadratic algebras and singular middle matrices. -/
theorem odd_linear_wedge (U V J : Mat R 8) (a b c d : R) :
    CommutatorIdentities.odd (a • U+b • V) (c • U+d • V) J =
      (a*d-b*c) • CommutatorIdentities.odd U V J := by
  unfold CommutatorIdentities.odd
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_sub,smul_smul,sub_smul]
  module

/-- Both physical donor factors can be retained, with no unit or
centralizer assumption. Only the scalar wedge of the weights
can obstruct vanishing of the resulting odd commutator. -/
theorem odd_donor_wedge (P Q U V J : Mat R 8) (a b c d : R) :
    CommutatorIdentities.odd (P*(a • U+b • V)*Q)
      (P*(c • U+d • V)*Q) J =
      (a*d-b*c) • CommutatorIdentities.odd (P*U*Q) (P*V*Q) J := by
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  exact odd_linear_wedge (P*U*Q) (P*V*Q) J a b c d

end
end Brent.Paper2.Nonlinear.Agent61BoundaryClosure
