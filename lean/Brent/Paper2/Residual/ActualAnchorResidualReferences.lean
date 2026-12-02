import Brent.Paper2.Residual.ActualAnchorResidualReferenceData
import Brent.Paper2.Residual.ActualAnchorSpectralCoordinates

/-! Exact reference bindings used by the original Hcol. The original
Gaussian C inverse is identified by the already checked reference inverse
identity and a new exact product certificate. -/
namespace Brent.Paper2.Residual.ActualAnchorResidualData
open ActualAnchor ActualAnchorSpectralData
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def normalizedR (g : Fin 9) (k : Fin 4) : M :=
  regularReceiver g k * referenceInverse g 1

def normalizedS (g : Fin 9) (k : Fin 4) : M :=
  tt g 1 k * referenceInverse g 2

def sourceU (g : Fin 9) : M :=
  (if moving g then regularReceiver g 0 else tt g 0 0) * referenceInverse g 0

def sourceV (g : Fin 9) : M := if moving g then 1 else 1-sourceU g

def covarianceModel (g : Fin 9) : M :=
  (reference g 2-reference g 3) *
    (reference g 1*reference g 2*reference g 0-
      reference g 0*reference g 3*reference g 1)

def derivativeModel (g : Fin 9) : M :=
  (reference g 2-reference g 3) *
    (if moving g then reference g 2 else
      reference g 1*reference g 2+reference g 0*reference g 3) * referenceInverse g 3

private theorem reference_0_U : ∀ i j : Fin 8,
    (sourceU 0) i j = reference 0 0 i j := by decide +kernel

private theorem reference_1_U : ∀ i j : Fin 8,
    (sourceU 1) i j = reference 1 0 i j := by decide +kernel

private theorem reference_2_U : ∀ i j : Fin 8,
    (sourceU 2) i j = reference 2 0 i j := by decide +kernel

private theorem reference_3_U : ∀ i j : Fin 8,
    (sourceU 3) i j = reference 3 0 i j := by decide +kernel

private theorem reference_4_U : ∀ i j : Fin 8,
    (sourceU 4) i j = reference 4 0 i j := by decide +kernel

private theorem reference_5_U : ∀ i j : Fin 8,
    (sourceU 5) i j = reference 5 0 i j := by decide +kernel

private theorem reference_6_U : ∀ i j : Fin 8,
    (sourceU 6) i j = reference 6 0 i j := by decide +kernel

private theorem reference_7_U : ∀ i j : Fin 8,
    (sourceU 7) i j = reference 7 0 i j := by decide +kernel

private theorem reference_8_U : ∀ i j : Fin 8,
    (sourceU 8) i j = reference 8 0 i j := by decide +kernel

private theorem U_entries (g : Fin 9) :
    sourceU g = reference g 0 := by
  apply Matrix.ext
  intro i j
  fin_cases g
  · exact reference_0_U i j
  · exact reference_1_U i j
  · exact reference_2_U i j
  · exact reference_3_U i j
  · exact reference_4_U i j
  · exact reference_5_U i j
  · exact reference_6_U i j
  · exact reference_7_U i j
  · exact reference_8_U i j

private theorem reference_0_V : ∀ i j : Fin 8,
    ((if moving 0 then (1 : M) else 1-reference 0 0)) i j = reference 0 1 i j := by decide +kernel

private theorem reference_1_V : ∀ i j : Fin 8,
    ((if moving 1 then (1 : M) else 1-reference 1 0)) i j = reference 1 1 i j := by decide +kernel

private theorem reference_2_V : ∀ i j : Fin 8,
    ((if moving 2 then (1 : M) else 1-reference 2 0)) i j = reference 2 1 i j := by decide +kernel

private theorem reference_3_V : ∀ i j : Fin 8,
    ((if moving 3 then (1 : M) else 1-reference 3 0)) i j = reference 3 1 i j := by decide +kernel

private theorem reference_4_V : ∀ i j : Fin 8,
    ((if moving 4 then (1 : M) else 1-reference 4 0)) i j = reference 4 1 i j := by decide +kernel

private theorem reference_5_V : ∀ i j : Fin 8,
    ((if moving 5 then (1 : M) else 1-reference 5 0)) i j = reference 5 1 i j := by decide +kernel

private theorem reference_6_V : ∀ i j : Fin 8,
    ((if moving 6 then (1 : M) else 1-reference 6 0)) i j = reference 6 1 i j := by decide +kernel

private theorem reference_7_V : ∀ i j : Fin 8,
    ((if moving 7 then (1 : M) else 1-reference 7 0)) i j = reference 7 1 i j := by decide +kernel

private theorem reference_8_V : ∀ i j : Fin 8,
    ((if moving 8 then (1 : M) else 1-reference 8 0)) i j = reference 8 1 i j := by decide +kernel

private theorem V_entries (g : Fin 9) :
    (if moving g then (1 : M) else 1-reference g 0) = reference g 1 := by
  apply Matrix.ext
  intro i j
  fin_cases g
  · exact reference_0_V i j
  · exact reference_1_V i j
  · exact reference_2_V i j
  · exact reference_3_V i j
  · exact reference_4_V i j
  · exact reference_5_V i j
  · exact reference_6_V i j
  · exact reference_7_V i j
  · exact reference_8_V i j

private theorem reference_0_R2 : ∀ i j : Fin 8,
    (normalizedR 0 2) i j = reference 0 2 i j := by decide +kernel

private theorem reference_1_R2 : ∀ i j : Fin 8,
    (normalizedR 1 2) i j = reference 1 2 i j := by decide +kernel

private theorem reference_2_R2 : ∀ i j : Fin 8,
    (normalizedR 2 2) i j = reference 2 2 i j := by decide +kernel

private theorem reference_3_R2 : ∀ i j : Fin 8,
    (normalizedR 3 2) i j = reference 3 2 i j := by decide +kernel

private theorem reference_4_R2 : ∀ i j : Fin 8,
    (normalizedR 4 2) i j = reference 4 2 i j := by decide +kernel

private theorem reference_5_R2 : ∀ i j : Fin 8,
    (normalizedR 5 2) i j = reference 5 2 i j := by decide +kernel

private theorem reference_6_R2 : ∀ i j : Fin 8,
    (normalizedR 6 2) i j = reference 6 2 i j := by decide +kernel

private theorem reference_7_R2 : ∀ i j : Fin 8,
    (normalizedR 7 2) i j = reference 7 2 i j := by decide +kernel

private theorem reference_8_R2 : ∀ i j : Fin 8,
    (normalizedR 8 2) i j = reference 8 2 i j := by decide +kernel

private theorem R2_entries (g : Fin 9) :
    normalizedR g 2 = reference g 2 := by
  apply Matrix.ext
  intro i j
  fin_cases g
  · exact reference_0_R2 i j
  · exact reference_1_R2 i j
  · exact reference_2_R2 i j
  · exact reference_3_R2 i j
  · exact reference_4_R2 i j
  · exact reference_5_R2 i j
  · exact reference_6_R2 i j
  · exact reference_7_R2 i j
  · exact reference_8_R2 i j

private theorem reference_0_S2 : ∀ i j : Fin 8,
    (normalizedS 0 2) i j = reference 0 3 i j := by decide +kernel

private theorem reference_1_S2 : ∀ i j : Fin 8,
    (normalizedS 1 2) i j = reference 1 3 i j := by decide +kernel

private theorem reference_2_S2 : ∀ i j : Fin 8,
    (normalizedS 2 2) i j = reference 2 3 i j := by decide +kernel

private theorem reference_3_S2 : ∀ i j : Fin 8,
    (normalizedS 3 2) i j = reference 3 3 i j := by decide +kernel

private theorem reference_4_S2 : ∀ i j : Fin 8,
    (normalizedS 4 2) i j = reference 4 3 i j := by decide +kernel

private theorem reference_5_S2 : ∀ i j : Fin 8,
    (normalizedS 5 2) i j = reference 5 3 i j := by decide +kernel

private theorem reference_6_S2 : ∀ i j : Fin 8,
    (normalizedS 6 2) i j = reference 6 3 i j := by decide +kernel

private theorem reference_7_S2 : ∀ i j : Fin 8,
    (normalizedS 7 2) i j = reference 7 3 i j := by decide +kernel

private theorem reference_8_S2 : ∀ i j : Fin 8,
    (normalizedS 8 2) i j = reference 8 3 i j := by decide +kernel

private theorem S2_entries (g : Fin 9) :
    normalizedS g 2 = reference g 3 := by
  apply Matrix.ext
  intro i j
  fin_cases g
  · exact reference_0_S2 i j
  · exact reference_1_S2 i j
  · exact reference_2_S2 i j
  · exact reference_3_S2 i j
  · exact reference_4_S2 i j
  · exact reference_5_S2 i j
  · exact reference_6_S2 i j
  · exact reference_7_S2 i j
  · exact reference_8_S2 i j

private theorem reference_0_C_model : ∀ i j : Fin 8,
    (covarianceModel 0) i j = reference 0 4 i j := by decide +kernel

private theorem reference_1_C_model : ∀ i j : Fin 8,
    (covarianceModel 1) i j = reference 1 4 i j := by decide +kernel

private theorem reference_2_C_model : ∀ i j : Fin 8,
    (covarianceModel 2) i j = reference 2 4 i j := by decide +kernel

private theorem reference_3_C_model : ∀ i j : Fin 8,
    (covarianceModel 3) i j = reference 3 4 i j := by decide +kernel

private theorem reference_4_C_model : ∀ i j : Fin 8,
    (covarianceModel 4) i j = reference 4 4 i j := by decide +kernel

private theorem reference_5_C_model : ∀ i j : Fin 8,
    (covarianceModel 5) i j = reference 5 4 i j := by decide +kernel

private theorem reference_6_C_model : ∀ i j : Fin 8,
    (covarianceModel 6) i j = reference 6 4 i j := by decide +kernel

private theorem reference_7_C_model : ∀ i j : Fin 8,
    (covarianceModel 7) i j = reference 7 4 i j := by decide +kernel

private theorem reference_8_C_model : ∀ i j : Fin 8,
    (covarianceModel 8) i j = reference 8 4 i j := by decide +kernel

private theorem C_model_entries (g : Fin 9) :
    covarianceModel g = reference g 4 := by
  apply Matrix.ext
  intro i j
  fin_cases g
  · exact reference_0_C_model i j
  · exact reference_1_C_model i j
  · exact reference_2_C_model i j
  · exact reference_3_C_model i j
  · exact reference_4_C_model i j
  · exact reference_5_C_model i j
  · exact reference_6_C_model i j
  · exact reference_7_C_model i j
  · exact reference_8_C_model i j

private theorem reference_0_D_model : ∀ i j : Fin 8,
    (derivativeModel 0) i j = reference 0 6 i j := by decide +kernel

private theorem reference_1_D_model : ∀ i j : Fin 8,
    (derivativeModel 1) i j = reference 1 6 i j := by decide +kernel

private theorem reference_2_D_model : ∀ i j : Fin 8,
    (derivativeModel 2) i j = reference 2 6 i j := by decide +kernel

private theorem reference_3_D_model : ∀ i j : Fin 8,
    (derivativeModel 3) i j = reference 3 6 i j := by decide +kernel

private theorem reference_4_D_model : ∀ i j : Fin 8,
    (derivativeModel 4) i j = reference 4 6 i j := by decide +kernel

private theorem reference_5_D_model : ∀ i j : Fin 8,
    (derivativeModel 5) i j = reference 5 6 i j := by decide +kernel

private theorem reference_6_D_model : ∀ i j : Fin 8,
    (derivativeModel 6) i j = reference 6 6 i j := by decide +kernel

private theorem reference_7_D_model : ∀ i j : Fin 8,
    (derivativeModel 7) i j = reference 7 6 i j := by decide +kernel

private theorem reference_8_D_model : ∀ i j : Fin 8,
    (derivativeModel 8) i j = reference 8 6 i j := by decide +kernel

private theorem D_model_entries (g : Fin 9) :
    derivativeModel g = reference g 6 := by
  apply Matrix.ext
  intro i j
  fin_cases g
  · exact reference_0_D_model i j
  · exact reference_1_D_model i j
  · exact reference_2_D_model i j
  · exact reference_3_D_model i j
  · exact reference_4_D_model i j
  · exact reference_5_D_model i j
  · exact reference_6_D_model i j
  · exact reference_7_D_model i j
  · exact reference_8_D_model i j

private theorem reference_0_C_inverse : ∀ i j : Fin 8,
    (reference 0 5*reference 0 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_1_C_inverse : ∀ i j : Fin 8,
    (reference 1 5*reference 1 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_2_C_inverse : ∀ i j : Fin 8,
    (reference 2 5*reference 2 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_3_C_inverse : ∀ i j : Fin 8,
    (reference 3 5*reference 3 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_4_C_inverse : ∀ i j : Fin 8,
    (reference 4 5*reference 4 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_5_C_inverse : ∀ i j : Fin 8,
    (reference 5 5*reference 5 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_6_C_inverse : ∀ i j : Fin 8,
    (reference 6 5*reference 6 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_7_C_inverse : ∀ i j : Fin 8,
    (reference 7 5*reference 7 4) i j = (1 : M) i j := by decide +kernel

private theorem reference_8_C_inverse : ∀ i j : Fin 8,
    (reference 8 5*reference 8 4) i j = (1 : M) i j := by decide +kernel

theorem C_inverse_product (g : Fin 9) : reference g 5*reference g 4=1 := by
  apply Matrix.ext
  intro i j
  fin_cases g
  · exact reference_0_C_inverse i j
  · exact reference_1_C_inverse i j
  · exact reference_2_C_inverse i j
  · exact reference_3_C_inverse i j
  · exact reference_4_C_inverse i j
  · exact reference_5_C_inverse i j
  · exact reference_6_C_inverse i j
  · exact reference_7_C_inverse i j
  · exact reference_8_C_inverse i j

theorem U_binding (g : Fin 9) : sourceU g = reference g 0 := U_entries g

theorem V_binding (g : Fin 9) : sourceV g = reference g 1 := by
  rw [sourceV, U_binding]
  exact V_entries g

theorem R2_binding (g : Fin 9) : normalizedR g 2 = reference g 2 := R2_entries g

theorem S2_binding (g : Fin 9) : normalizedS g 2 = reference g 3 := S2_entries g

theorem group_C_eq (g : Fin 9) :
    (group g).C =
      let U := (if moving g then (group g).R 0 else tt g 0 0)*(group g).Yinv
      let V : M := if moving g then 1 else 1-U
      let R := (group g).R 2*(group g).Rinv
      let S := (group g).S 2*(group g).Sinv
      (R-S)*(V*R*U-U*S*V) := by
  simp only [group, ActualAnchor.cache_eq]

theorem group_D_eq (g : Fin 9) :
    (group g).D =
      let U := (if moving g then (group g).R 0 else tt g 0 0)*(group g).Yinv
      let V : M := if moving g then 1 else 1-U
      let R := (group g).R 2*(group g).Rinv
      let S := (group g).S 2*(group g).Sinv
      (R-S)*(if moving g then R else V*R+U*S)*(group g).Binv := by
  simp only [group, ActualAnchor.cache_eq]

theorem C_binding (g : Fin 9) : (group g).C = reference g 4 := by
  rw [group_C_eq]
  simp only [Yinv_binding, Rinv_binding, Sinv_binding]
  change (normalizedR g 2-normalizedS g 2) *
    (sourceV g*normalizedR g 2*sourceU g-
      sourceU g*normalizedS g 2*sourceV g) = reference g 4
  rw [U_binding, V_binding, R2_binding, S2_binding]
  exact C_model_entries g

theorem D_binding (g : Fin 9) : (group g).D = reference g 6 := by
  rw [group_D_eq]
  simp only [Yinv_binding, Rinv_binding, Sinv_binding, Binv_binding]
  change (normalizedR g 2-normalizedS g 2) *
    (if moving g then normalizedR g 2 else
      sourceV g*normalizedR g 2+sourceU g*normalizedS g 2) *
      referenceInverse g 3 = reference g 6
  rw [U_binding, V_binding, R2_binding, S2_binding]
  exact D_model_entries g

theorem Cinv_binding (g : Fin 9) : (group g).Cinv = reference g 5 := by
  have hold : (group g).Cinv*(group g).C=1 :=
    Matrix.ext (fun i j => (reference_inverses g i j).2.2.2.2)
  have hnew : reference g 5*(group g).C=1 := by
    rw [C_binding]
    exact C_inverse_product g
  exact (Matrix.inv_eq_left_inv hold).symm.trans (Matrix.inv_eq_left_inv hnew)

end Brent.Paper2.Residual.ActualAnchorResidualData
