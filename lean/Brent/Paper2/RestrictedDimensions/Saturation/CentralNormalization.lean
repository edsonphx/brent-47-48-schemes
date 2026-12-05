import Brent.Paper2.RestrictedDimensions.Saturation.ActionGerm

/-! Normalization by the three central scalars, on the actual generic
group chart near the identity. This removes G_2(3,3) and the two
summand-47 scaling parameters without changing the acted-on surface. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

section Central
variable {R : Type*} [CommRing R]

def centralMatrixScale (a : Rˣ) (P : (Matrix (Fin 4) (Fin 4) R)ˣ) :
    (Matrix (Fin 4) (Fin 4) R)ˣ where
  val := (a : R) • P.val
  inv := (↑a⁻¹ : R) • P.inv
  val_inv := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp
  inv_val := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp

/-- Central rescaling of the three vertex matrices can be exactly
compensated by the two summand scales, even away from the identity. -/
theorem central_identity (d : Dec R)
    (P Q T : (Matrix (Fin 4) (Fin 4) R)ˣ)
    (a b c : Rˣ) (l m : Terms → Rˣ) :
    ((d.changeBasis (centralMatrixScale a P) (centralMatrixScale b Q)
      (centralMatrixScale c T)).rescale
      (fun s => a⁻¹*b*l s) (fun s => b⁻¹*c*m s)) =
    ((d.changeBasis P Q T).rescale l m) := by
  apply point_eq <;> intro s e
  · change ((a⁻¹*b*l s : Rˣ) : R) *
      ((((a : R) • P.val).transpose *
        (fun i j => d.u s (i,j))) *
        ((↑b⁻¹ : R) • Q.inv).transpose) e.1 e.2 =
      (l s : R) * (P.val.transpose *
        (fun i j => d.u s (i,j)) * Q.inv.transpose) e.1 e.2
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.smul_apply,smul_eq_mul,Units.val_mul]
    calc
      _ = ((↑a⁻¹ : R)*(a : R))*((b : R)*(↑b⁻¹ : R))*
        ((l s : R) * (P.val.transpose *
          (fun i j => d.u s (i,j)) * Q.inv.transpose) e.1 e.2) := by ring
      _ = _ := by simp
  · change ((b⁻¹*c*m s : Rˣ) : R) *
      ((((b : R) • Q.val).transpose *
        (fun i j => d.v s (i,j))) *
        ((↑c⁻¹ : R) • T.inv).transpose) e.1 e.2 =
      (m s : R) * (Q.val.transpose *
        (fun i j => d.v s (i,j)) * T.inv.transpose) e.1 e.2
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.smul_apply,smul_eq_mul,Units.val_mul]
    calc
      _ = ((↑b⁻¹ : R)*(b : R))*((c : R)*(↑c⁻¹ : R))*
        ((m s : R) * (Q.val.transpose *
          (fun i j => d.v s (i,j)) * T.inv.transpose) e.1 e.2) := by ring
      _ = _ := by simp
  · change (↑((a⁻¹*b*l s)⁻¹) : R) * (↑((b⁻¹*c*m s)⁻¹) : R) *
      (((↑a⁻¹ : R) • P.inv) * (fun i j => d.w s (i,j)) *
        ((c : R) • T.val)) e.1 e.2 =
      (↑((l s)⁻¹) : R) * (↑((m s)⁻¹) : R) *
        (P.inv * (fun i j => d.w s (i,j)) * T.val) e.1 e.2
    simp only [mul_inv_rev,inv_inv,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.smul_apply,smul_eq_mul,Units.val_mul]
    calc
      _ = ((↑a⁻¹ : R)*(a : R))*((↑b⁻¹ : R)*(b : R))*
        ((↑c⁻¹ : R)*(c : R))*
        ((↑((l s)⁻¹) : R) * (↑((m s)⁻¹) : R) *
          (P.inv * (fun i j => d.w s (i,j)) * T.val) e.1 e.2) := by ring
      _ = _ := by simp


structure ActionData (R : Type*) [CommRing R] where
  matrix : Fin 3 → (Matrix (Fin 4) (Fin 4) R)ˣ
  scale : Terms → Fin 2 → Rˣ

def centralFactors (A : ActionData R) (a : Rˣ) : Fin 3 → Rˣ :=
  ![a * A.scale 47 1 * A.scale 47 0, a * A.scale 47 1, a]

def normalizedAction (A : ActionData R)
    (hu : IsUnit ((A.matrix 2).val 3 3)) : ActionData R where
  matrix g := centralMatrixScale (centralFactors A hu.unit⁻¹ g) (A.matrix g)
  scale s m :=
    if m = 0 then (centralFactors A hu.unit⁻¹ 0)⁻¹ *
      centralFactors A hu.unit⁻¹ 1 * A.scale s 0
    else (centralFactors A hu.unit⁻¹ 1)⁻¹ *
      centralFactors A hu.unit⁻¹ 2 * A.scale s 1

theorem normalizedAction_preserves (A : ActionData R)
    (hu : IsUnit ((A.matrix 2).val 3 3)) (p : Dec R) :
    action p (normalizedAction A hu).matrix (normalizedAction A hu).scale =
      action p A.matrix A.scale := by
  simpa only [action,normalizedAction,if_pos rfl,show (1 : Fin 2) ≠ 0 by decide,if_false]
    using central_identity p (A.matrix 0) (A.matrix 1) (A.matrix 2)
      (centralFactors A hu.unit⁻¹ 0) (centralFactors A hu.unit⁻¹ 1)
      (centralFactors A hu.unit⁻¹ 2) (fun s => A.scale s 0) (fun s => A.scale s 1)

theorem normalizedAction_matrix (A : ActionData R)
    (hu : IsUnit ((A.matrix 2).val 3 3)) :
    ((normalizedAction A hu).matrix 2).val 3 3 = 1 := by
  change (↑hu.unit⁻¹ : R) * (A.matrix 2).val 3 3 = 1
  rw [← hu.unit_spec,← Units.val_mul,inv_mul_cancel,Units.val_one]

theorem normalizedAction_scale (A : ActionData R)
    (hu : IsUnit ((A.matrix 2).val 3 3)) (m : Fin 2) :
    (normalizedAction A hu).scale 47 m = 1 := by
  fin_cases m <;> simp [normalizedAction,centralFactors,mul_inv_rev,mul_assoc]

end Central

section Germ
variable (K : Type) [Field K] {n : Nat}

def chartAction (slot : Gen → Option (Fin n)) : ActionData (Germ K n) :=
  ⟨matrixUnit K slot,scaleUnit K slot⟩

theorem chartAction_matrix_residue (slot : Gen → Option (Fin n)) (g : Fin 3) :
    Units.map (residue K n).mapMatrix.toMonoidHom ((chartAction K slot).matrix g) = 1 :=
  matrixUnit_residue K slot g

theorem chartAction_scale_residue (slot : Gen → Option (Fin n)) (s : Terms) (m : Fin 2) :
    Units.map (residue K n).toMonoidHom ((chartAction K slot).scale s m) = 1 :=
  scaleUnit_residue K slot s m

theorem chartAction_diag_unit (slot : Gen → Option (Fin n)) :
    IsUnit (((chartAction K slot).matrix 2).val 3 3) := by
  apply isUnit_of_residue_ne_zero K n
  have h := congrArg (fun U : (Matrix (Fin 4) (Fin 4) K)ˣ => U.val 3 3)
    (chartAction_matrix_residue K slot 2)
  change residue K n ((chartAction K slot).matrix 2).val 3 3 = 1 at h
  rw [h]
  exact one_ne_zero

def normalizedChartAction (slot : Gen → Option (Fin n)) : ActionData (Germ K n) :=
  normalizedAction (chartAction K slot) (chartAction_diag_unit K slot)

theorem normalization_factor_residue (slot : Gen → Option (Fin n)) (g : Fin 3) :
    Units.map (residue K n).toMonoidHom
      (centralFactors (chartAction K slot) (chartAction_diag_unit K slot).unit⁻¹ g) = 1 := by
  have hu : Units.map (residue K n).toMonoidHom (chartAction_diag_unit K slot).unit = 1 := by
    apply Units.ext
    change residue K n (↑(chartAction_diag_unit K slot).unit : Germ K n) = 1
    rw [(chartAction_diag_unit K slot).unit_spec]
    exact congrArg (fun U : (Matrix (Fin 4) (Fin 4) K)ˣ => U.val 3 3)
      (chartAction_matrix_residue K slot 2)
  fin_cases g <;> simp [centralFactors,hu,chartAction_scale_residue]

theorem normalizedChart_matrix_residue (slot : Gen → Option (Fin n)) (g : Fin 3) :
    (((normalizedChartAction K slot).matrix g).val).map (residue K n) = 1 := by
  ext a b
  have hc := congrArg (fun u : Kˣ => (u : K))
    (normalization_factor_residue K slot g)
  have hm := congrArg (fun U : (Matrix (Fin 4) (Fin 4) K)ˣ => U.val a b)
    (chartAction_matrix_residue K slot g)
  change residue K n (↑(centralFactors (chartAction K slot)
    (chartAction_diag_unit K slot).unit⁻¹ g) *
      ((chartAction K slot).matrix g).val a b) = (1 : Matrix (Fin 4) (Fin 4) K) a b
  rw [map_mul]
  change residue K n (↑(centralFactors (chartAction K slot)
    (chartAction_diag_unit K slot).unit⁻¹ g)) *
    residue K n ((chartAction K slot).matrix g).val a b = _
  rw [hc,hm,one_mul]

theorem normalizedChart_scale_residue (slot : Gen → Option (Fin n))
    (s : Terms) (m : Fin 2) :
    Units.map (residue K n).toMonoidHom ((normalizedChartAction K slot).scale s m) = 1 := by
  fin_cases m <;> simp [normalizedChartAction,normalizedAction,
    normalization_factor_residue,chartAction_scale_residue]

end Germ
end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.normalizedAction_preserves
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.normalizedAction_matrix
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.normalizedAction_scale
