import Brent.Paper2.Nonlinear.Agent51GraphBoundaryDonor
import Brent.Paper2.Nonlinear.Agent51GraphBoundaryJet

/-! Finite-boundary cancellation over a commutative ring, including
the quadratic algebra and its dual numbers. All cancellations use
actual units, never field inversion or division by a zero divisor. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundary
open scoped BigOperators
open CrossProjectorBinding (vec vec_injective Even8 blockAt8 blockAt8_left blockAt8_right)
open CrossPolynomialOperator (block)
open Receiving.Agent32OddInterior (Odd8)
noncomputable section

section Ring
variable {R : Type*} [CommRing R]
abbrev Mat8 (R : Type*) := Matrix (Fin 8) (Fin 8) R
abbrev Mat4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

theorem right_cancel_unit {S : Type*} [Monoid S] (a b c : S)
    (hc : IsUnit c) (h : a*c=b*c) : a=b := by
  obtain ⟨u,rfl⟩ := hc
  have he := congrArg (fun x : S => x*(↑u⁻¹ : S)) h
  simpa only [mul_assoc,Units.mul_inv,mul_one] using he

theorem commute_ratio_unit {S : Type*} [Monoid S] (a B n d : S)
    (hd : IsUnit d) (hB : B*d=n) (hn : Commute a n) (hc : Commute a d) :
    Commute a B := by
  show a*B=B*a
  apply right_cancel_unit _ _ d hd
  calc
    (a*B)*d=a*n := by rw [mul_assoc,hB]
    _=n*a := hn.eq
    _=(B*d)*a := by rw [hB]
    _=(B*a)*d := by rw [mul_assoc,mul_assoc,hc.eq]

theorem scalar_of_unit_minor (x a z : Mat4 R)
    (hm : IsUnit (BoundaryCentralizerRank.minor x a).det)
    (hx : Commute x z) (ha : Commute a z) :
    z=z 0 0 • (1 : Mat4 R) := by
  let w := z-z 0 0 • (1 : Mat4 R)
  have hw0 : w 0 0=0 := by simp [w,Matrix.sub_apply,Matrix.smul_apply]
  have hcomm (b : Mat4 R) (h : Commute b z) : Commute b w := by
    apply h.sub_right
    show b*(z 0 0 • (1 : Mat4 R))=(z 0 0 • (1 : Mat4 R))*b
    simp [Matrix.mul_smul,Matrix.smul_mul]
  have hv := BoundaryCentralizerRank.operator_annihilates x a w
    (hcomm x hx) (hcomm a ha)
  let v : Fin 15 → R := fun j => vec w j.succ
  have hz : (BoundaryCentralizerRank.minor x a).mulVec v=0 := by
    funext i
    have hi := congrFun hv (BoundaryCentralizerRank.selected i)
    change (∑ j : Fin 16,BoundaryCentralizerRank.operator x a
      (BoundaryCentralizerRank.selected i) j*vec w j)=0 at hi
    rw [Fin.sum_univ_succ] at hi
    have h0 : vec w 0=0 := hw0
    rw [h0,mul_zero,zero_add] at hi
    exact hi
  have hv0 := Closure.mulVec_zero_of_unit_det _ hm v hz
  have hflat : vec w=0 := by
    funext i
    refine Fin.cases ?_ (fun j => congrFun hv0 j) i
    exact hw0
  have hw : w=0 := vec_injective (by simpa using hflat)
  exact sub_eq_zero.mp hw

def gradeProj : Mat8 R :=
  fun i j => if i=j ∧ i.val<4 then 1 else 0

theorem odd_projection (N : Mat8 R) (hN : Odd8 N) :
    gradeProj*N=N*(1-gradeProj) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gradeProj,Matrix.mul_apply,Matrix.sub_apply,Matrix.one_apply,
      Fin.sum_univ_succ,Fin.ofNat,Odd8] at * <;>
    simp_all

theorem even_of_projection (B : Mat8 R) (h : Commute gradeProj B) :
    Even8 B := by
  intro i j hij
  have he := congrFun (congrFun h.eq i) j
  fin_cases i <;> fin_cases j <;>
    norm_num [gradeProj,Matrix.mul_apply,Fin.sum_univ_succ,Fin.ofNat] at he hij ⊢ <;>
    first | contradiction | exact he | exact he.symm

theorem ratio_even (B N0 N1 : Mat8 R) (hN0 : Odd8 N0) (hN1 : Odd8 N1)
    (hu : IsUnit N1) (hB : B*N1=N0) : Even8 B := by
  apply even_of_projection
  show gradeProj*B=B*gradeProj
  apply right_cancel_unit _ _ N1 hu
  calc
    (gradeProj*B)*N1=gradeProj*N0 := by rw [mul_assoc,hB]
    _=N0*(1-gradeProj) := odd_projection N0 hN0
    _=B*(N1*(1-gradeProj)) := by rw [← mul_assoc,hB]
    _=B*(gradeProj*N1) := by rw [odd_projection N1 hN1]
    _=(B*gradeProj)*N1 := by rw [mul_assoc]

theorem common_scalar_unit (B Y : Mat8 R) (he : Even8 B)
    (hY : IsUnit (blockAt8 Y 0 1)) (hBY : Commute B Y)
    (a d : R) (h0 : block B 0=a • (1 : Mat4 R))
    (h1 : block B 1=d • (1 : Mat4 R)) :
    B=a • (1 : Mat8 R) := by
  have h := congrArg (fun M : Mat8 R => blockAt8 M 0 1) hBY.eq
  rw [blockAt8_left _ _ he,blockAt8_right _ _ he,h0,h1] at h
  have h' : (a • (1 : Mat4 R))*blockAt8 Y 0 1=
      (d • (1 : Mat4 R))*blockAt8 Y 0 1 := by
    simpa only [Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul] using h
  have hs : a=d := by
    have he := right_cancel_unit _ _ _ hY h'
    simpa [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] using
      congrFun (congrFun he 0) 0
  have h1' : block B 1=a • (1 : Mat4 R) := by rw [h1,hs]
  ext i j
  have he' := he i j
  have hh0 := congrFun (congrFun h0 (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  have hh1 := congrFun (congrFun h1' (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  fin_cases i <;> fin_cases j <;>
    norm_num [block,Matrix.smul_apply,Matrix.one_apply,Fin.ofNat] at he' hh0 hh1 ⊢ <;>
    first | exact hh0 | exact hh1 | exact he'

/-- The physical finite-boundary argument in unit form. In contrast
to the earlier field-only argument it applies directly to any dual
extension of the boundary algebra, if its actual source identities
have been lifted. -/
theorem finite_proportional_of_units_ratio_even
    (X Y A J N0 N1 T0 T1 D : Mat8 R)
    (hT1 : IsUnit T1) (hD : IsUnit D) (hJ : IsUnit J)
    (hN0 : N0=T0*D) (hN1 : N1=T1*D)
    (ho0 : Odd8 N0) (ho1 : Odd8 N1)
    (hXe : Even8 X)
    (hY : IsUnit (blockAt8 Y 0 1))
    (hX0 : Commute X T0) (hX1 : Commute X T1)
    (hY0 : Commute Y T0) (hY1 : Commute Y T1)
    (hA0 : Commute A (N0*J)) (hA1 : Commute A (N1*J))
    (hminor : ∀ g : Fin 2,IsUnit (BoundaryCentralizerRank.minor
      (block X g) (block A g)).det) :
    ∃ a : R,N0=a • N1 := by
  obtain ⟨u,hu⟩ := hT1
  let B := T0*(↑u⁻¹ : Mat8 R)
  have hBT : B*T1=T0 := by
    rw [← hu]
    simp only [B,mul_assoc,Units.inv_mul,mul_one]
  have hBN : B*N1=N0 := by rw [hN0,hN1,← mul_assoc,hBT]
  have hTu : IsUnit T1 := ⟨u,hu⟩
  have hNu : IsUnit N1 := by rw [hN1]; exact hTu.mul hD
  have hBe := ratio_even B N0 N1 ho0 ho1 hNu hBN
  have hXB := commute_ratio_unit X B T0 T1 hTu hBT hX0 hX1
  have hYB := commute_ratio_unit Y B T0 T1 hTu hBT hY0 hY1
  have hAB := commute_ratio_unit A B (N0*J) (N1*J)
    (hNu.mul hJ) (by rw [← mul_assoc,hBN]) hA0 hA1
  have hb (g : Fin 2) : block B g=block B g 0 0 • (1 : Mat4 R) := by
    apply scalar_of_unit_minor _ _ _ (hminor g)
    · show block X g*block B g=block B g*block X g
      change block X g*blockAt8 B g g=block B g*blockAt8 X g g
      rw [← blockAt8_left _ _ hXe,← blockAt8_left _ _ hBe,hXB.eq]
    · show block A g*block B g=block B g*block A g
      change block A g*blockAt8 B g g=block B g*blockAt8 A g g
      rw [← blockAt8_right _ _ hBe,← blockAt8_left _ _ hBe,hAB.eq]
  have hs := common_scalar_unit B Y hBe hY hYB.symm _ _ (hb 0) (hb 1)
  have hr : N0=block B 0 0 0 • N1 := by
    have he := congrArg (fun M : Mat8 R => M*N1) hs
    exact hBN.symm.trans (by simpa only [Matrix.smul_mul,one_mul] using he)
  exact ⟨_,hr⟩

/-- Scalar proportionality implies the odd identity for the selected middle matrix. -/
theorem finite_odd_of_units_ratio_even
    (X Y A J N0 N1 T0 T1 D : Mat8 R)
    (hT1 : IsUnit T1) (hD : IsUnit D) (hJ : IsUnit J)
    (hN0 : N0=T0*D) (hN1 : N1=T1*D)
    (ho0 : Odd8 N0) (ho1 : Odd8 N1)
    (hXe : Even8 X)
    (hY : IsUnit (blockAt8 Y 0 1))
    (hX0 : Commute X T0) (hX1 : Commute X T1)
    (hY0 : Commute Y T0) (hY1 : Commute Y T1)
    (hA0 : Commute A (N0*J)) (hA1 : Commute A (N1*J))
    (hminor : ∀ g : Fin 2,IsUnit (BoundaryCentralizerRank.minor
      (block X g) (block A g)).det) :
    CommutatorIdentities.odd N0 N1 J=0 := by
  obtain ⟨a,ha⟩ := finite_proportional_of_units_ratio_even X Y A J N0 N1 T0 T1 D
    hT1 hD hJ hN0 hN1 ho0 ho1 hXe hY hX0 hX1 hY0 hY1 hA0 hA1 hminor
  unfold CommutatorIdentities.odd
  simp only [ha,Matrix.smul_mul,Matrix.mul_smul,sub_self]

/-- Compatibility interface; parity of A is not needed because the donor ratio is even. -/
theorem finite_odd_of_units
    (X Y A J N0 N1 T0 T1 D : Mat8 R)
    (hT1 : IsUnit T1) (hD : IsUnit D) (hJ : IsUnit J)
    (hN0 : N0=T0*D) (hN1 : N1=T1*D)
    (ho0 : Odd8 N0) (ho1 : Odd8 N1)
    (hXe : Even8 X) (hAe : Even8 A)
    (hY : IsUnit (blockAt8 Y 0 1))
    (hX0 : Commute X T0) (hX1 : Commute X T1)
    (hY0 : Commute Y T0) (hY1 : Commute Y T1)
    (hA0 : Commute A (N0*J)) (hA1 : Commute A (N1*J))
    (hminor : ∀ g : Fin 2,IsUnit (BoundaryCentralizerRank.minor
      (block X g) (block A g)).det) :
    CommutatorIdentities.odd N0 N1 J=0 := by
  exact finite_odd_of_units_ratio_even X Y A J N0 N1 T0 T1 D
    hT1 hD hJ hN0 hN1 ho0 ho1 hXe hY hX0 hX1 hY0 hY1 hA0 hA1 hminor

end Ring
end
end Brent.Paper2.Nonlinear.Agent51GraphBoundary
