import Brent.Paper2.RestrictedDimensions.Saturation.SurfaceFirstOrder
import Brent.Paper2.RestrictedDimensions.Saturation.Substitution

/-! The actual 143-parameter morphism has the same first derivatives
as the previously checked ambient symmetry/curve/chart certificate.
The two surface parameters are not substituted by tangent directions. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily TrivSqZeroExt
open scoped BigOperators
noncomputable section

variable (K : Type) [Field K] {n : Nat}

def axisValue (slot : Gen → Option (Fin n)) (j : Fin n) (g : Gen) : K :=
  if slot g = some j then 1 else 0

theorem slotParam_jet (slot : Gen → Option (Fin n)) (j : Fin n) (g : Gen) :
    germJet K n j (slotParam K slot g) = (⟨0,axisValue K slot j g⟩ : DualNumber K) := by
  unfold slotParam axisValue
  cases hs : slot g with
  | none => simp
  | some i =>
    rw [germJet_param]
    by_cases hi : i=j <;> simp [hi] <;> rfl

def axisMatrix (slot : Gen → Option (Fin n)) (j : Fin n) (g : Fin 3) :
    Matrix (Fin 4) (Fin 4) K :=
  fun a b => axisValue K slot j (matrixSlot g a b)

theorem matrixUnit_jet (slot : Gen → Option (Fin n)) (j : Fin n) (g : Fin 3) :
    Units.map (germJet K n j).mapMatrix.toMonoidHom (matrixUnit K slot g) =
      matrixJet (axisMatrix K slot j g) := by
  apply Units.ext
  ext a b
  change germJet K n j ((matrixUnit K slot g).val a b) =
    (matrixJet (axisMatrix K slot j g)).val a b
  rw [matrixUnit_val,chartMatrix,map_add,slotParam_jet,matrixJet_val]
  by_cases h : a=b <;> simp [Matrix.one_apply,h,axisMatrix] <;> rfl

theorem scaleUnit_jet (slot : Gen → Option (Fin n)) (j : Fin n) (s : Terms) (m : Fin 2) :
    Units.map (germJet K n j).toMonoidHom (scaleUnit K slot s m) =
      Jets.scalarJet (axisValue K slot j (scaleSlot s m)) := by
  apply Units.ext
  change germJet K n j (scaleUnit K slot s m).val = _
  rw [scaleUnit_val,chartScale,map_add,map_one,slotParam_jet]
  rfl

theorem matrixJet_zero :
    matrixJet (0 : Matrix (Fin 4) (Fin 4) K) = 1 := by
  apply Units.ext
  ext a b
  by_cases h : a=b <;> simp [Matrix.one_apply,h] <;> rfl

theorem scalarJet_zero : Jets.scalarJet (0 : K) = 1 := by
  apply Units.ext
  rfl

private theorem matrixSlot_iff :
    ∀ (k : Gen) (g : Fin 3) (a b : Fin 4),
      matrixSlot g a b = k ↔ k.val < 48 ∧
      Fin.ofNat 3 (k.val/16) = g ∧ Fin.ofNat 4 (k.val/4) = a ∧
      Fin.ofNat 4 k.val = b := by decide +kernel

private theorem scaleSlot_iff :
    ∀ (k : Gen) (s : Terms) (m : Fin 2),
      scaleSlot s m = k ↔ 48 ≤ k.val ∧
        (k.val-48)/2 = s.val ∧ (k.val-48)%2 = m.val := by decide +kernel

theorem orbit_axis_matrix (i : Fin 141) (g : Fin 3) :
    axisMatrix K normSlot (orbitIndex i) g = Orbit.matrixDirection (chosen i) g := by
  ext a b
  unfold axisMatrix axisValue
  rw [if_congr (normSlot_orbit _ i) rfl rfl]
  rw [if_congr (matrixSlot_iff (chosen i) g a b) rfl rfl]
  by_cases hk : (chosen i).val < 48
  · simp [Orbit.matrixDirection,hk,Decomposition.vertexUnit,Matrix.single_apply,
      and_assoc,eq_comm]
  · simp [Orbit.matrixDirection,hk]

theorem orbit_axis_scale (i : Fin 141) (s : Terms) (m : Fin 2) :
    axisValue K normSlot (orbitIndex i) (scaleSlot s m) =
      Orbit.scalarDirection (chosen i) s m := by
  unfold axisValue Orbit.scalarDirection
  rw [if_congr (normSlot_orbit _ i) rfl rfl,
    if_congr (scaleSlot_iff (chosen i) s m) rfl rfl]

theorem action_tangent_orbit (p : Dec K) (k : Gen) (x : V) :
    (action (p.map (Jets.constant K))
      (fun g => matrixJet (Orbit.matrixDirection k g))
      (fun s m => Jets.scalarJet (Orbit.scalarDirection k s m))).tangentPart.coordinates x =
        Orbit.coefficient p k x := by
  rcases x with ⟨s,m,a,b⟩
  by_cases hk : k.val < 48
  · have hzero (s : Terms) (j : Fin 2) : Orbit.scalarDirection (R:=K) k s j = 0 := by
      simp [Orbit.scalarDirection,show ¬ 48 ≤ k.val by omega]
    unfold action
    simp only [hzero,scalarJet_zero]
    have he (d : Dec (DualNumber K)) : d.rescale (fun _ => 1) (fun _ => 1) = d := by
      apply point_eq <;> intro s a <;> simp [Decomposition.rescale]
    rw [he,Decomposition.tangent_changeBasis]
    simp only [Orbit.matrixDirection,hk,if_true]
    rw [Decomposition.vertexVariation_unit]
    simp [Orbit.coefficient,hk]
  · have hm (g : Fin 3) : Orbit.matrixDirection (R:=K) k g = 0 := by
      simp [Orbit.matrixDirection,hk]
    unfold action
    simp only [hm,matrixJet_zero,Decomposition.changeBasis_identity]
    cases m <;> simp [Decomposition.tangentPart,Decomposition.coordinates,
      Decomposition.rescale,Jets.scalarJet,Jets.constant,DualNumber.snd_mul,
      Orbit.coefficient,hk] <;> ring

section Surface
variable [CharZero K]

theorem chartSurface_symJet (c : Fin 4) (t : K) (ht : t ≠ 0) (i : Fin 141) :
    (chartSurface K c t ht tIndex hIndex).map
      (germJet K 143 (orbitIndex i)) = (point Lwh.family t).map (Jets.constant K) := by
  let f := germJet K 143 (orbitIndex i)
  let d := surfaceDen K c t ht tIndex hIndex
  have hT : tIndex ≠ orbitIndex i := by
    intro h
    have he := congrArg Fin.val h
    simp [tIndex,orbitIndex] at he
    omega
  have hH : hIndex ≠ orbitIndex i := by
    intro h
    have he := congrArg Fin.val h
    simp [hIndex,orbitIndex] at he
    omega
  have ht' : f (tParam K t tIndex) = Jets.constant K t := by
    simp [f,tParam_jet,hT,Jets.constant]
  have hh' : f (param K 143 hIndex) = 0 := by
    simp [f,germJet_param,hH]
  have he := actualSurface_map f c _ _ d (d.map f)
  have he' : (chartSurface K c t ht tIndex hIndex).map f =
      actualSurface c (Jets.constant K t) 0
        (by simpa only [ht',hh'] using d.map f) := by
    simpa only [chartSurface,ht',hh'] using he
  rw [he',surface_constant c t ht]

theorem normalized_sym_derivative (c : Fin 4) (t : K) (ht : t ≠ 0)
    (i : Fin 141) (x : V) :
    derivative (normalizedFamily K c t ht) (orbitIndex i) x =
      Orbit.coefficient (point Lwh.family t) (chosen i) x := by
  have he : (normalizedFamily K c t ht).map (germJet K 143 (orbitIndex i)) =
      action ((point Lwh.family t).map (Jets.constant K))
        (fun g => matrixJet (Orbit.matrixDirection (chosen i) g))
        (fun s m => Jets.scalarJet (Orbit.scalarDirection (chosen i) s m)) := by
    unfold normalizedFamily chartFamily
    rw [action_map,chartSurface_symJet K c t ht i]
    simp only [matrixUnit_jet,scaleUnit_jet,orbit_axis_matrix,orbit_axis_scale]
  have hd : derivative (normalizedFamily K c t ht) (orbitIndex i) x =
      ((normalizedFamily K c t ht).map (germJet K 143 (orbitIndex i))).tangentPart.coordinates x := by
    rcases x with ⟨s,m,a⟩
    cases m <;> rfl
  rw [hd,he,action_tangent_orbit]

theorem surface_axis_action_identity (c : Fin 4) (t : K) (ht : t ≠ 0)
    (j : Fin 143) (hz : ∀ g, normSlot g ≠ some j) :
    (normalizedFamily K c t ht).map (germJet K 143 j) =
      (chartSurface K c t ht tIndex hIndex).map (germJet K 143 j) := by
  unfold normalizedFamily chartFamily
  rw [action_map]
  have hm (g : Fin 3) : axisMatrix K normSlot j g = 0 := by
    ext a b
    simp [axisMatrix,axisValue,hz]
  have hs (s : Terms) (m : Fin 2) : axisValue K normSlot j (scaleSlot s m) = 0 := by
    simp [axisValue,hz]
  simp only [matrixUnit_jet,scaleUnit_jet,hm,hs,matrixJet_zero,scalarJet_zero,action_identity]

theorem normalized_t_derivative (c : Fin 4) (t : K) (ht : t ≠ 0) (x : V) :
    derivative (normalizedFamily K c t ht) tIndex x =
      (RestrictedTangents.Transverse.curveVelocity t).coordinates x := by
  let f := germJet K 143 tIndex
  let d := surfaceDen K c t ht tIndex hIndex
  have hT : f (tParam K t tIndex) = (⟨t,1⟩ : DualNumber K) := by
    simp [f,tParam_jet]
  have hH : f (param K 143 hIndex) = 0 := by
    simp [f,germJet_param,show hIndex ≠ tIndex by decide]
  have he := actualSurface_map f c _ _ d (d.map f)
  have he' : (chartSurface K c t ht tIndex hIndex).map f =
      actualSurface c (⟨t,1⟩ : DualNumber K) 0
        (by simpa only [hT,hH] using d.map f) := by
    simpa only [chartSurface,hT,hH] using he
  have hd : derivative (normalizedFamily K c t ht) tIndex x =
      ((normalizedFamily K c t ht).map f).tangentPart.coordinates x := by
    rcases x with ⟨s,m,a⟩
    cases m <;> rfl
  rw [hd,surface_axis_action_identity K c t ht tIndex normSlot_no_t,he',surface_t_first c t ht]

theorem normalized_h_derivative (c : Fin 4) (t : K) (ht : t ≠ 0) (x : V) :
    derivative (normalizedFamily K c t ht) hIndex x =
      (RestrictedTangents.Transverse.chartVelocity c t).coordinates x := by
  let f := germJet K 143 hIndex
  let d := surfaceDen K c t ht tIndex hIndex
  have hT : f (tParam K t tIndex) = Jets.constant K t := by
    simp [f,tParam_jet,Jets.constant,show tIndex ≠ hIndex by decide]
  have hH : f (param K 143 hIndex) = (⟨0,1⟩ : DualNumber K) := by
    simp [f,germJet_param] <;> rfl
  have he := actualSurface_map f c _ _ d (d.map f)
  have he' : (chartSurface K c t ht tIndex hIndex).map f =
      actualSurface c (Jets.constant K t) (⟨0,1⟩ : DualNumber K)
        (by simpa only [hT,hH] using d.map f) := by
    simpa only [chartSurface,hT,hH] using he
  have hd : derivative (normalizedFamily K c t ht) hIndex x =
      ((normalizedFamily K c t ht).map f).tangentPart.coordinates x := by
    rcases x with ⟨s,m,a⟩
    cases m <;> rfl
  rw [hd,surface_axis_action_identity K c t ht hIndex normSlot_no_h,he',surface_h_first c t ht]

end Surface
end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.normalized_sym_derivative
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.normalized_t_derivative
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.normalized_h_derivative
