import Mathlib.Data.Matrix.Basic

/-! A unit matrix of successive row powers gives a polynomial
description of the full centralizer. The argument works over a
commutative ring and does not require an eigenvalue extension. -/
namespace Brent.Paper2.Nonlinear.CyclicMatrixCentralizer
open scoped BigOperators
variable {R : Type*} [CommRing R] {n : Nat}
local notation "M" => Matrix (Fin n) (Fin n) R

def rowPowers (G : M) (r : Fin n) : M :=
  fun k j => (G^k.val) r j

theorem equal_of_cyclic_row (G A B : M) (r : Fin n)
    (hG : IsUnit (rowPowers G r))
    (hA : Commute G A) (hB : Commute G B)
    (hrow : ∀ j, A r j=B r j) : A=B := by
  let D := A-B
  have hD : Commute G D := hA.sub_right hB
  have hz : rowPowers G r*D=0 := by
    ext k j
    change ((G^k.val)*D) r j=0
    rw [(hD.pow_left k.val).eq,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp only [D,Matrix.sub_apply,hrow,sub_self,zero_mul]
  have hd : D=0 := hG.mul_left_cancel (by simpa only [mul_zero] using hz)
  exact sub_eq_zero.mp hd

theorem polynomial_of_cyclic (G A : M) (r : Fin n)
    (hG : IsUnit (rowPowers G r)) (hA : Commute G A) :
    ∃ c : Fin n → R, A=∑ i : Fin n,c i • G^i.val := by
  obtain ⟨U,hU⟩ := hG
  let rowA : M := fun _ j => A r j
  let c : Fin n → R := fun i => (rowA*(↑U⁻¹ : M)) r i
  let P : M := ∑ i : Fin n,c i • G^i.val
  have hmul : (rowA*(↑U⁻¹ : M))*rowPowers G r=rowA := by
    rw [← hU,mul_assoc,Units.inv_mul,mul_one]
  have hr (j : Fin n) : P r j=A r j := by
    have h := congrArg (fun T : M => T r j) hmul
    simpa only [P,c,rowA,rowPowers,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul] using h
  have hP : Commute G P := by
    show G*P=P*G
    simp only [P,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [((Commute.refl G).pow_right i.val).eq]
  refine ⟨c,?_⟩
  exact equal_of_cyclic_row G A P r ⟨U,hU⟩ hA hP (fun j => (hr j).symm)

/-- Any two matrices in the centralizer of a row-cyclic matrix commute.
Only the original unit row-power certificate is needed. -/
theorem commute_of_cyclic (G A B : M) (r : Fin n)
    (hG : IsUnit (rowPowers G r))
    (hA : Commute G A) (hB : Commute G B) : Commute A B := by
  obtain ⟨c,hc⟩ := polynomial_of_cyclic G A r hG hA
  rw [hc]
  show _*B=B*_
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,(hB.pow_left i.val).eq]

/-- A cross equation in a second reference chart closes the original
commutator when the changed generator is cyclic. The two inverse
identities are explicit, so no cancellation by an unproved unit occurs. -/
theorem commute_of_changed_reference (A B C Bi : M) (r : Fin n)
    (hBiB : Bi*B=1) (hBBi : B*Bi=1)
    (hcyc : IsUnit (rowPowers (A*Bi) r))
    (hAB : Commute A B) (hcross : Commute (A*Bi) (C*Bi)) :
    Commute B C := by
  have hGB : Commute (A*Bi) B := by
    show (A*Bi)*B=B*(A*Bi)
    calc
      _ = A := by rw [mul_assoc,hBiB,mul_one]
      _ = B*(A*Bi) := by
        rw [← mul_assoc,← hAB.eq,mul_assoc,hBBi,mul_one]
  have hGC : Commute (A*Bi) C := by
    simpa only [mul_assoc,hBiB,mul_one] using hcross.mul_right hGB
  exact commute_of_cyclic (A*Bi) B C r hcyc hGB hGC

end Brent.Paper2.Nonlinear.CyclicMatrixCentralizer
