import Brent.Paper2.Residual.ActualGroupReferences
import Brent.Paper2.Residual.RelativeChartAssembly

/-! Actual physical data and block identities. All nine groups
use the same residual vector from the actual pivot hull. -/
namespace Brent.Paper2.Residual.ActualGroupData
open scoped BigOperators
open MvPowerSeries Spectral
open RelativePivotHull (Hull)
open ActualGroupReferences
open RationalAnchor (I moving mode group)
open RelativeParameter (parameter)
open PhysicalGroupPullback (Data AtMark)
open RelativeReferenceLift (reference_unit)
noncomputable section

variable (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=parameter*e i)

theorem invMark (A : M Hull) (u : IsUnit A) (B Bi : M Rat)
    (hA : A.map constantCoeff=B) (hB : Bi*B=1) :
    (↑u.unit⁻¹ : M Hull).map constantCoeff=Bi := by
  have h := congrArg (fun T : M Hull => T.map constantCoeff) (Units.inv_mul u.unit)
  rw [Matrix.map_mul,Matrix.map_one,u.unit_spec,hA] at h
  exact (Nonlinear.Receiving.inv_of_left B _ h).symm.trans
    (Nonlinear.Receiving.inv_of_left B _ hB)

def F (g : Fin 9) (k : Fin 4) : M Hull :=
  R P hP s hs g k*(↑(R_unit P hP s hs g).unit⁻¹ : M Hull)
def G (g : Fin 9) (k : Fin 4) : M Hull :=
  rawS s g k*(↑(S_unit s g).unit⁻¹ : M Hull)
def A (g : Fin 9) (k : Fin 4) : M Hull :=
  targetY s g k*(↑(targetY_unit s g e he).unit⁻¹ : M Hull)
def B (g : Fin 9) (k : Fin 4) : M Hull :=
  F P hP s hs g k-G s g k

theorem F_mark (g : Fin 9) (k : Fin 4) :
    (F P hP s hs g k).map constantCoeff=(group g).R k*(group g).Rinv := by
  rw [F,Matrix.map_mul,R_mark]
  congr 1
  apply invMark _ _ _ _ (R_mark P hP s hs g 0)
  exact Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.1)
theorem G_mark (g : Fin 9) (k : Fin 4) :
    (G s g k).map constantCoeff=(group g).S k*(group g).Sinv := by
  rw [G,Matrix.map_mul,rawS_mark]
  congr 1
  apply invMark _ _ _ _ (rawS_mark s g 0)
  exact Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.1)
theorem A_mark (g : Fin 9) (k : Fin 4) :
    (A s e he g k).map constantCoeff=(group g).Y k*(group g).Yinv := by
  rw [A,Matrix.map_mul,targetY_mark s g k e he]
  congr 1
  apply invMark _ _ _ _ (targetY_mark s g 0 e he)
  exact Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).1)
theorem B_mark (g : Fin 9) (k : Fin 4) :
    (B P hP s hs g k).map constantCoeff=
      (group g).R k*(group g).Rinv-(group g).S k*(group g).Sinv := by
  rw [B,Matrix.map_sub,F_mark,G_mark]
theorem B2_mark (g : Fin 9) :
    (B P hP s hs g 2).map constantCoeff=(group g).B := by
  rw [B_mark]
  simp [group,Nonlinear.Receiving.cache_eq]
theorem B_unit (g : Fin 9) : IsUnit (B P hP s hs g 2) := by
  apply reference_unit
  rw [B2_mark]
  have h := Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.2.1)
  exact isUnit_of_mul_isUnit_right (show IsUnit
    ((group g).Binv*(group g).B) by rw [h]; exact isUnit_one)
def X (g : Fin 9) : M Hull :=
  B P hP s hs g 1*(↑(B_unit P hP s hs g).unit⁻¹ : M Hull)
def Z (g : Fin 9) : M Hull :=
  B P hP s hs g 3*(↑(B_unit P hP s hs g).unit⁻¹ : M Hull)
theorem X_mark (g : Fin 9) : (X P hP s hs g).map constantCoeff=(group g).X := by
  rw [X,Matrix.map_mul,B_mark,invMark _ _ _ _ (B2_mark P hP s hs g)
    (Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.2.1))]
  simp [group,Nonlinear.Receiving.cache_eq]
theorem Z_mark (g : Fin 9) : (Z P hP s hs g).map constantCoeff=(group g).Z := by
  rw [Z,Matrix.map_mul,B_mark,invMark _ _ _ _ (B2_mark P hP s hs g)
    (Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.2.1))]
  simp [group,Nonlinear.Receiving.cache_eq]
def Yinv (g : Fin 9) : M Hull := ↑(Y_unit s g).unit⁻¹
theorem Yinv_mark (g : Fin 9) :
    (Yinv s g).map constantCoeff=(group g).Yinv :=
  invMark _ _ _ _ (rawY_mark s g 0)
    (Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).1))
def U (g : Fin 9) : M Hull := rawR s g 0*Yinv s g
def V (g : Fin 9) : M Hull := 1-U s g
def Ubar (g : Fin 9) : M Hull :=
  (if moving g then R P hP s hs g 0 else rawR s g 0)*Yinv s g
theorem U_binding (g : Fin 9) :
    U s g=(if moving g then parameter else 1) • Ubar P hP s hs g := by
  by_cases hm : moving g=true
  · have hR : R P hP s hs g 0=movingR P hP s hs g 0 := dif_pos hm
    rw [U,Ubar,if_pos hm,if_pos hm,hR,movingR_binding P hP s hs g hm 0,Matrix.smul_mul]
  · simp [U,Ubar,hm]
def Cbar (g : Fin 9) : M Hull :=
  B P hP s hs g 2*
    (V s g*F P hP s hs g 2*Ubar P hP s hs g-
      Ubar P hP s hs g*G s g 2*V s g)
def D (g : Fin 9) : M Hull :=
  B P hP s hs g 2*(V s g*F P hP s hs g 2+U s g*G s g 2)*
    (↑(B_unit P hP s hs g).unit⁻¹ : M Hull)
theorem Ubar_mark (g : Fin 9) :
    (Ubar P hP s hs g).map constantCoeff=
      (if moving g then (group g).R 0 else RationalAnchor.tt g 0 0)*(group g).Yinv := by
  rw [Ubar,Matrix.map_mul,Yinv_mark]
  split <;> first | rw [R_mark]; rfl | exact congrArg (fun A => A*(group g).Yinv) (rawR_mark s g 0)
theorem U_mark (g : Fin 9) :
    (U s g).map constantCoeff=RationalAnchor.tt g 0 0*(group g).Yinv := by
  rw [U,Matrix.map_mul,rawR_mark,Yinv_mark]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem moving_receiver_zero (g : Fin 9) (hm : moving g=true) :
    RationalAnchor.tt g 0 0=0 := by
  fin_cases g <;> simp [moving] at hm <;> decide +kernel
theorem V_mark (g : Fin 9) :
    (V s g).map constantCoeff=
      if moving g then 1 else 1-RationalAnchor.tt g 0 0*(group g).Yinv := by
  rw [V,Matrix.map_sub,Matrix.map_one,U_mark]
  by_cases hm : moving g=true
  · rw [if_pos hm,moving_receiver_zero g hm,zero_mul,sub_zero]
  · rw [if_neg hm]
theorem Cbar_mark (g : Fin 9) :
    (Cbar P hP s hs g).map constantCoeff=(group g).C := by
  simp only [Cbar,Matrix.map_mul,Matrix.map_sub,B2_mark,V_mark,F_mark,G_mark,Ubar_mark]
  by_cases hm : moving g=true <;>
    simp [group,Nonlinear.Receiving.cache_eq,hm]
theorem D_mark (g : Fin 9) :
    (D P hP s hs g).map constantCoeff=(group g).D := by
  simp only [D,Matrix.map_mul,Matrix.map_add,B2_mark,V_mark,F_mark,G_mark,U_mark]
  rw [invMark _ _ _ _ (B2_mark P hP s hs g)
    (Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.2.1))]
  by_cases hm : moving g=true
  · rw [if_pos hm,moving_receiver_zero g hm]
    simp [group,Nonlinear.Receiving.cache_eq,hm]
  · simp [group,Nonlinear.Receiving.cache_eq,hm]
theorem C_unit (g : Fin 9) : IsUnit (Cbar P hP s hs g) := by
  apply reference_unit
  rw [Cbar_mark]
  have h := Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.2.2)
  exact isUnit_of_mul_isUnit_right (show IsUnit
    ((group g).Cinv*(group g).C) by rw [h]; exact isUnit_one)

def data (g : Fin 9) : Data Hull where
  W := ActualGroupFrames.W s g
  Y := (Y_unit s g).unit
  a := A s e he g 1
  b := A s e he g 2
  c := A s e he g 3
  X := X P hP s hs g
  Z := Z P hP s hs g
  C := (C_unit P hP s hs g).unit
  D := D P hP s hs g

theorem marks (g : Fin 9) : AtMark constantCoeff g (data P hP s hs e he g) := by
  refine ⟨ActualGroupFrames.W_mark s g,Yinv_mark s g,?_,?_,?_,
    X_mark P hP s hs g,Z_mark P hP s hs g,?_,D_mark P hP s hs g⟩
  · simpa [group,Nonlinear.Receiving.cache_eq] using A_mark s e he g 1
  · simpa [group,Nonlinear.Receiving.cache_eq] using A_mark s e he g 2
  · simpa [group,Nonlinear.Receiving.cache_eq] using A_mark s e he g 3
  · exact invMark _ _ _ _ (Cbar_mark P hP s hs g)
      (Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.2.2.2))
theorem Cact_binding (g : Fin 9) :
    Spectral.bottomLeft (U s g) (B_unit P hP s hs g).unit
      (F P hP s hs g 2) (G s g 2)=
      if moving g then parameter • (data P hP s hs e he g).C.val
      else (data P hP s hs e he g).C.val := by
  unfold Spectral.bottomLeft
  rw [(B_unit P hP s hs g).unit_spec]
  change B P hP s hs g 2*(V s g*F P hP s hs g 2*U s g-
    U s g*G s g 2*V s g)=_
  have hh := U_binding P hP s hs g
  conv_lhs => rw [hh]
  simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  change (if moving g then parameter else 1) • Cbar P hP s hs g=_
  change _=if moving g then parameter • (↑(C_unit P hP s hs g).unit : M Hull)
    else ↑(C_unit P hP s hs g).unit
  rw [(C_unit P hP s hs g).unit_spec]
  split <;> simp

theorem total_actual (g : Fin 9) (k : Fin 4) :
    Spectral.total (U s g) (F P hP s hs g k) (G s g k)=rawY s g k*Yinv s g := by
  apply NormalizedTotal.total_binding (rawY s g 0) (rawR s g 0)
    (rawS s g 0) (rawR s g k) (rawS s g k) (Y_unit s g).unit
  · exact (Y_unit s g).unit_spec
  · rfl
  · exact R_ratio P hP s hs g k
  · unfold G
    rw [← (S_unit s g).unit_spec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
theorem A_binding (g : Fin 9) (k : Fin 4) :
    targetY s g k=A s e he g k*targetY s g 0 := by
  unfold A
  rw [← (targetY_unit s g e he).unit_spec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

theorem perturbed (g : Fin 9) :
    let d := data P hP s hs e he g
    Spectral.total (U s g) (F P hP s hs g 1) (G s g 1)=
      d.a+parameter • PhysicalGroupPullback.da g d e ∧
    Spectral.total (U s g) (F P hP s hs g 2) (G s g 2)=
      d.b+parameter • PhysicalGroupPullback.db g d e ∧
    Spectral.total (U s g) (F P hP s hs g 3) (G s g 3)=
      d.c+parameter • PhysicalGroupPullback.dc g d e := by
  dsimp only
  have hY : (data P hP s hs e he g).Y.val=
      targetY s g 0+parameter • PhysicalGroupPullback.errorMap g (ActualGroupFrames.W s g) 0 e := by
    change (↑(Y_unit s g).unit : M Hull)=_
    rw [(Y_unit s g).unit_spec,error_binding s g 0 e he]
  have h := PhysicalGroupPullback.normalization_eq g (data P hP s hs e he g)
    parameter e (targetY s g 0) (targetY s g 1) (targetY s g 2) (targetY s g 3)
    hY (A_binding s e he g 1) (A_binding s e he g 2) (A_binding s e he g 3)
  rw [total_actual,total_actual,total_actual,
    error_binding s g 1 e he,error_binding s g 2 e he,error_binding s g 3 e he]
  exact h

def blocks (g : Fin 9)
    (ha : Commute (data P hP s hs e he g).a (data P hP s hs e he g).b)
    (hb : Commute (data P hP s hs e he g).a (data P hP s hs e he g).c)
    (hc : Commute (data P hP s hs e he g).b (data P hP s hs e he g).c)
    (hF : ∀ i j, Commute (F P hP s hs g i) (F P hP s hs g j))
    (hG : ∀ i j, Commute (G s g i) (G s g j)) :
    ClosureFromGraphFamilies.BlockEquations g (data P hP s hs e he g) parameter e := by
  have h := Spectral.normalized_total_identities (U s g) (B_unit P hP s hs g).unit
    (F P hP s hs g 1) (F P hP s hs g 2) (F P hP s hs g 3)
    (G s g 1) (G s g 2) (G s g 3) ((B_unit P hP s hs g).unit_spec.symm)
    (hF 1 2) (hF 2 3) (hF 1 3) (hG 1 2) (hG 2 3) (hG 1 3)
  dsimp only at h
  obtain ⟨h₁,h₂,h₃⟩ := perturbed P hP s hs e he g
  rw [h₁,h₂,h₃] at h
  let d := data P hP s hs e he g
  let Cact := Spectral.bottomLeft (U s g) (B_unit P hP s hs g).unit
    (F P hP s hs g 2) (G s g 2)
  have hX : Spectral.topRight (B_unit P hP s hs g).unit
    (F P hP s hs g 1) (G s g 1)=d.X := rfl
  have hZ : Spectral.topRight (B_unit P hP s hs g).unit
    (F P hP s hs g 3) (G s g 3)=d.Z := rfl
  have hD : Spectral.bottomRight (U s g) (B_unit P hP s hs g).unit
    (F P hP s hs g 2) (G s g 2)=d.D := by
    unfold Spectral.bottomRight
    rw [(B_unit P hP s hs g).unit_spec]
    rfl
  rw [hX,hZ,hD] at h
  refine ⟨ha,hb,hc,Cact,Cact_binding P hP s hs e he g,h.1,?_⟩
  unfold CommutatorVariation.transfer
  calc
    _ = bracket (d.a+parameter • PhysicalGroupPullback.da g d e) d.Z+
      bracket d.X (d.c+parameter • PhysicalGroupPullback.dc g d e)+
      bracket d.X d.Z*d.D+
      d.Z*(d.b+parameter • PhysicalGroupPullback.db g d e)*d.X-
      d.X*(d.b+parameter • PhysicalGroupPullback.db g d e)*d.Z := by abel
    _ = 0 := h.2

end
end Brent.Paper2.Residual.ActualGroupData
