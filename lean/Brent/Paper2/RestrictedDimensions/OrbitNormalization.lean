import Brent.Paper2.RestrictedDimensions.Family25
import Brent.Paper2.RestrictedDimensions.ImageDimension
import Mathlib.Data.Fin.SuccPred

/-! The three central scalar directions are removed at the level of
the genuine action, before forming the image. In particular 141 is
not inferred from a tangent-space dimension. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

variable {K : Type} [Field K]

def scaleMatrixUnit (a : Kˣ) (P : (Matrix (Fin 4) (Fin 4) K)ˣ) :
    (Matrix (Fin 4) (Fin 4) K)ˣ where
  val := (a : K) • P.val
  inv := (↑a⁻¹ : K) • P.inv
  val_inv := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp
  inv_val := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp

/-- Central rescaling of the three vertex matrices can be exactly
compensated by the two summand scales, even away from the identity. -/
theorem central_action_identity (d : Dec K)
    (P Q T : (Matrix (Fin 4) (Fin 4) K)ˣ)
    (a b c : Kˣ) (l m : Terms → Kˣ) :
    ((d.changeBasis (scaleMatrixUnit a P) (scaleMatrixUnit b Q)
      (scaleMatrixUnit c T)).rescale
      (fun s => a⁻¹*b*l s) (fun s => b⁻¹*c*m s)) =
    ((d.changeBasis P Q T).rescale l m) := by
  apply point_eq <;> intro s e
  · change ((a⁻¹*b*l s : Kˣ) : K) *
      ((((a : K) • P.val).transpose *
        (fun i j => d.u s (i,j))) *
        ((↑b⁻¹ : K) • Q.inv).transpose) e.1 e.2 =
      (l s : K) * (P.val.transpose *
        (fun i j => d.u s (i,j)) * Q.inv.transpose) e.1 e.2
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.smul_apply,smul_eq_mul,Units.val_mul]
    calc
      _ = ((↑a⁻¹ : K)*(a : K))*((b : K)*(↑b⁻¹ : K))*
        ((l s : K) * (P.val.transpose *
          (fun i j => d.u s (i,j)) * Q.inv.transpose) e.1 e.2) := by ring
      _ = _ := by simp
  · change ((b⁻¹*c*m s : Kˣ) : K) *
      ((((b : K) • Q.val).transpose *
        (fun i j => d.v s (i,j))) *
        ((↑c⁻¹ : K) • T.inv).transpose) e.1 e.2 =
      (m s : K) * (Q.val.transpose *
        (fun i j => d.v s (i,j)) * T.inv.transpose) e.1 e.2
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.smul_apply,smul_eq_mul,Units.val_mul]
    calc
      _ = ((↑b⁻¹ : K)*(b : K))*((c : K)*(↑c⁻¹ : K))*
        ((m s : K) * (Q.val.transpose *
          (fun i j => d.v s (i,j)) * T.inv.transpose) e.1 e.2) := by ring
      _ = _ := by simp
  · change (↑((a⁻¹*b*l s)⁻¹) : K) * (↑((b⁻¹*c*m s)⁻¹) : K) *
      (((↑a⁻¹ : K) • P.inv) * (fun i j => d.w s (i,j)) *
        ((c : K) • T.val)) e.1 e.2 =
      (↑((l s)⁻¹) : K) * (↑((m s)⁻¹) : K) *
        (P.inv * (fun i j => d.w s (i,j)) * T.val) e.1 e.2
    simp only [mul_inv_rev,inv_inv,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.smul_apply,smul_eq_mul,Units.val_mul]
    calc
      _ = ((↑a⁻¹ : K)*(a : K))*((↑b⁻¹ : K)*(b : K))*
        ((↑c⁻¹ : K)*(c : K))*
        ((↑((l s)⁻¹) : K) * (↑((m s)⁻¹) : K) *
          (P.inv * (fun i j => d.w s (i,j)) * T.val) e.1 e.2) := by ring
      _ = _ := by simp

theorem matrix_unit_nonzero_entry (P : (Matrix (Fin 4) (Fin 4) K)ˣ) :
    ∃ i j, P.val i j ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  have hz : P.val = 0 := by ext i j; exact h i j
  exact P.ne_zero hz

/-- Every invertible matrix admits an actual chart with a prescribed
nonzero entry normalized to one. No determinant roots are required. -/
theorem exists_normalizing_scalar (P : (Matrix (Fin 4) (Fin 4) K)ˣ) :
    ∃ (a : Kˣ) (i j : Fin 4), (scaleMatrixUnit a P).val i j = 1 := by
  obtain ⟨i,j,h⟩ := matrix_unit_nonzero_entry P
  refine ⟨(Units.mk0 (P.val i j) h)⁻¹,i,j,?_⟩
  change (↑((Units.mk0 (P.val i j) h)⁻¹) : K)*P.val i j = 1
  simp

/-- Actual pointwise coverage by the normalized charts of the original
ordered symmetry group. Three scalar coordinates have been eliminated. -/
theorem orbit_normalized_cover (d : Dec K)
    (P Q T : (Matrix (Fin 4) (Fin 4) K)ˣ) (l m : Terms → Kˣ) :
    ∃ (P' Q' T' : (Matrix (Fin 4) (Fin 4) K)ˣ)
      (l' m' : Terms → Kˣ) (p q r : Fin 4 × Fin 4),
      P'.val p.1 p.2 = 1 ∧ Q'.val q.1 q.2 = 1 ∧ T'.val r.1 r.2 = 1 ∧
      ((d.changeBasis P' Q' T').rescale l' m') =
        ((d.changeBasis P Q T).rescale l m) := by
  obtain ⟨a,i,j,ha⟩ := exists_normalizing_scalar P
  obtain ⟨b,k,u,hb⟩ := exists_normalizing_scalar Q
  obtain ⟨c,v,w,hc⟩ := exists_normalizing_scalar T
  exact ⟨scaleMatrixUnit a P,scaleMatrixUnit b Q,scaleMatrixUnit c T,
    (fun s => a⁻¹*b*l s),(fun s => b⁻¹*c*m s),
    (i,j),(k,u),(v,w),ha,hb,hc,central_action_identity d P Q T a b c l m⟩

/-- Each normalized matrix has exactly fifteen free entries. -/
def normalizedEntries (pivot : Fin 16) (z : Fin 15 → K) (i : Fin 16) : K :=
  if h : i = pivot then 1 else z (Classical.choose (Fin.exists_succAbove_eq h))

theorem normalizedEntries_pivot (pivot : Fin 16) (z : Fin 15 → K) :
    normalizedEntries pivot z pivot = 1 := by simp [normalizedEntries]

theorem normalizedEntries_free (pivot : Fin 16) (z : Fin 15 → K)
    (i : Fin 15) : normalizedEntries pivot z (pivot.succAbove i) = z i := by
  unfold normalizedEntries
  split
  · rename_i h
    exact (Fin.succAbove_ne pivot i h).elim
  · rename_i h
    congr 1
    apply Fin.succAbove_right_injective
    exact Classical.choose_spec (Fin.exists_succAbove_eq h)

theorem normalizedEntries_cover (pivot : Fin 16) (v : Fin 16 → K)
    (hv : v pivot = 1) :
    normalizedEntries pivot (fun i => v (pivot.succAbove i)) = v := by
  funext j
  by_cases h : j = pivot
  · subst j
    rw [normalizedEntries_pivot,hv]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h
    rw [normalizedEntries_free]

/-- Three normalized 4x4 matrices, two scales per summand, and the
original t,h surface coordinates. This is the indexing type for each
rational parameter chart, not a claim that the image is equidimensional. -/
abbrev SaturationParameter := (Fin 3 × Fin 15) ⊕ ((Fin 48 × Fin 2) ⊕ Fin 2)

theorem saturation_parameter_card : Fintype.card SaturationParameter = 143 := by decide

end
end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.central_action_identity
#print axioms Brent.Paper2.RestrictedDimensions.orbit_normalized_cover
#print axioms Brent.Paper2.RestrictedDimensions.normalizedEntries_cover
#print axioms Brent.Paper2.RestrictedDimensions.saturation_parameter_card
