import Brent.Paper2.RestrictedDimensions.Saturation.CentralNormalization

/-! Explicit local substitutions between the full and normalized
parameter charts. They are homomorphisms of actual localized polynomial
rings; the two maps give equality of the image ideals, not just
containment of one family in the other. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily MvPolynomial
open scoped BigOperators
noncomputable section

variable (K : Type) [Field K] {n m : Nat}

def substitutePoly (z : Fin n → Germ K m) :
    MvPolynomial (Fin n) K →+* Germ K m :=
  eval₂Hom (algebraMap K (Germ K m)) z

theorem residue_substitutePoly (z : Fin n → Germ K m)
    (hz : ∀ i, residue K m (z i) = 0) :
    (residue K m).comp (substitutePoly K z) = constantCoeff := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [substitutePoly,residue_algebraMap_k]
  · intro i
    simp [substitutePoly,hz]

theorem substitutePoly_unit (z : Fin n → Germ K m)
    (hz : ∀ i, residue K m (z i) = 0)
    (q : (idealOfVars (Fin n) K).primeCompl) :
    IsUnit (substitutePoly K z q) := by
  apply isUnit_of_residue_ne_zero K m
  rw [← RingHom.comp_apply,residue_substitutePoly K z hz]
  exact fun h => q.2 ((mem_idealOfVars_iff K n _).mpr h)

def substitute (z : Fin n → Germ K m)
    (hz : ∀ i, residue K m (z i) = 0) : Germ K n →+* Germ K m :=
  IsLocalization.lift (M := (idealOfVars (Fin n) K).primeCompl)
    (substitutePoly_unit K z hz)

theorem substitute_algebraMap (z : Fin n → Germ K m)
    (hz : ∀ i, residue K m (z i) = 0) (q : MvPolynomial (Fin n) K) :
    substitute K z hz (algebraMap _ (Germ K n) q) = substitutePoly K z q :=
  IsLocalization.lift_eq _ _

@[simp] theorem substitute_param (z : Fin n → Germ K m)
    (hz : ∀ i, residue K m (z i) = 0) (i : Fin n) :
    substitute K z hz (param K n i) = z i := by
  rw [param,substitute_algebraMap]
  simp [substitutePoly]

@[simp] theorem substitute_const (z : Fin n → Germ K m)
    (hz : ∀ i, residue K m (z i) = 0) (a : K) :
    substitute K z hz (algebraMap K (Germ K n) a) =
      algebraMap K (Germ K m) a := by
  rw [algebraMap_germ K n,substitute_algebraMap]
  simp [substitutePoly]

def readSlot {R : Type*} [CommRing R] (A : ActionData R) (g : Gen) : R :=
  if g.val < 48 then
    let k : Fin 3 := Fin.ofNat 3 (g.val/16)
    let i : Fin 4 := Fin.ofNat 4 (g.val/4)
    let j : Fin 4 := Fin.ofNat 4 g.val
    (A.matrix k).val i j - (1 : Matrix (Fin 4) (Fin 4) R) i j
  else
    (A.scale (Fin.ofNat 48 ((g.val-48)/2))
      (Fin.ofNat 2 (g.val-48))).val - 1

private theorem matrix_decode :
    ∀ (g : Fin 3) (i j : Fin 4),
      (matrixSlot g i j).val < 48 ∧
      Fin.ofNat 3 ((matrixSlot g i j).val/16) = g ∧
      Fin.ofNat 4 ((matrixSlot g i j).val/4) = i ∧
      Fin.ofNat 4 (matrixSlot g i j).val = j := by decide +kernel

private theorem scale_decode :
    ∀ (s : Terms) (m : Fin 2),
      ¬ (scaleSlot s m).val < 48 ∧
      Fin.ofNat 48 (((scaleSlot s m).val-48)/2) = s ∧
      Fin.ofNat 2 ((scaleSlot s m).val-48) = m := by decide +kernel

theorem read_matrix {R : Type*} [CommRing R] (A : ActionData R)
    (g : Fin 3) (i j : Fin 4) :
    readSlot A (matrixSlot g i j) =
      (A.matrix g).val i j - (1 : Matrix (Fin 4) (Fin 4) R) i j := by
  rcases matrix_decode g i j with ⟨ha,hb,hc,hd⟩
  simp [readSlot,ha,hb,hc,hd]

theorem read_scale {R : Type*} [CommRing R] (A : ActionData R)
    (s : Terms) (m : Fin 2) :
    readSlot A (scaleSlot s m) = (A.scale s m).val - 1 := by
  rcases scale_decode s m with ⟨ha,hb,hc⟩
  simp [readSlot,ha,hb,hc]

theorem read_residue (A : ActionData (Germ K m))
    (hm : ∀ g, ((A.matrix g).val).map (residue K m) = 1)
    (hs : ∀ s j, residue K m (A.scale s j).val = 1) (g : Gen) :
    residue K m (readSlot A g) = 0 := by
  unfold readSlot
  split
  · simp only [map_sub]
    have h := congrFun (congrFun (hm (Fin.ofNat 3 (g.val/16)))
      (Fin.ofNat 4 (g.val/4))) (Fin.ofNat 4 g.val)
    change residue K m ((A.matrix _).val _ _) = _ at h
    rw [h]
    simp [Matrix.one_apply,apply_ite (residue K m)]
  · simp [hs]

theorem substitute_slotParam (slot : Gen → Option (Fin n))
    (z : Fin n → Germ K m) (hz : ∀ i, residue K m (z i) = 0) (g : Gen) :
    substitute K z hz (slotParam K slot g) = (slot g).elim 0 z := by
  unfold slotParam
  cases slot g <;> simp

theorem substitute_matrix (slot : Gen → Option (Fin n))
    (z : Fin n → Germ K m) (hz : ∀ i, residue K m (z i) = 0)
    (A : ActionData (Germ K m))
    (hslots : ∀ g, (slot g).elim 0 z = readSlot A g) (g : Fin 3) :
    Units.map (substitute K z hz).mapMatrix.toMonoidHom (matrixUnit K slot g) =
      A.matrix g := by
  apply Units.ext
  ext i j
  change substitute K z hz ((matrixUnit K slot g).val i j) =
    (A.matrix g).val i j
  rw [matrixUnit_val,chartMatrix,map_add,substitute_slotParam,hslots,read_matrix]
  simp only [Matrix.one_apply,apply_ite (substitute K z hz),map_one,map_zero]
  abel

theorem substitute_scale (slot : Gen → Option (Fin n))
    (z : Fin n → Germ K m) (hz : ∀ i, residue K m (z i) = 0)
    (A : ActionData (Germ K m))
    (hslots : ∀ g, (slot g).elim 0 z = readSlot A g)
    (s : Terms) (j : Fin 2) :
    Units.map (substitute K z hz).toMonoidHom (scaleUnit K slot s j) =
      A.scale s j := by
  apply Units.ext
  change substitute K z hz (scaleUnit K slot s j).val = (A.scale s j).val
  rw [scaleUnit_val,chartScale,map_add,map_one,substitute_slotParam,hslots,read_scale]
  abel

section Normalized
def normalizedValues (A : ActionData (Germ K m)) (t h : Germ K m) :
    Fin 143 → Germ K m := fun j =>
  if hj : j.val < 141 then readSlot A (chosen ⟨j.val,hj⟩)
  else if j = tIndex then t else h

theorem normalizedValues_t (A : ActionData (Germ K m)) (t h : Germ K m) :
    normalizedValues K A t h tIndex = t := by simp [normalizedValues,tIndex]

theorem normalizedValues_h (A : ActionData (Germ K m)) (t h : Germ K m) :
    normalizedValues K A t h hIndex = h := by simp [normalizedValues,tIndex,hIndex]

theorem normalizedValues_residue (A : ActionData (Germ K m)) (t h : Germ K m)
    (hm : ∀ g, ((A.matrix g).val).map (residue K m) = 1)
    (hs : ∀ s j, residue K m (A.scale s j).val = 1)
    (ht : residue K m t = 0) (hh : residue K m h = 0) :
    ∀ j, residue K m (normalizedValues K A t h j) = 0 := by
  intro j
  unfold normalizedValues
  split
  · exact read_residue K A hm hs _
  · split <;> assumption

theorem normSlot_none : ∀ g : Gen, normSlot g = none ↔
    g = matrixSlot 2 3 3 ∨ g = scaleSlot 47 0 ∨ g = scaleSlot 47 1 := by
  decide +kernel

theorem normSlot_lt (g : Gen) (j : Fin 143) (hj : normSlot g = some j) :
    j.val < 141 := by
  unfold normSlot at hj
  split_ifs at hj with h₁ h₂
  · have he := congrArg Fin.val (Option.some.inj hj)
    dsimp at he
    omega
  · have he := congrArg Fin.val (Option.some.inj hj)
    dsimp at he
    omega
  · contradiction

theorem normalizedValues_slots (A : ActionData (Germ K m)) (t h : Germ K m)
    (hm : (A.matrix 2).val 3 3 = 1)
    (hs : ∀ j, A.scale 47 j = 1) (g : Gen) :
    (normSlot g).elim 0 (normalizedValues K A t h) = readSlot A g := by
  cases hg : normSlot g with
  | none =>
    rcases (normSlot_none g).mp hg with h | h | h
    · rw [h,read_matrix,hm]
      simp [Matrix.one_apply]
    · rw [h,read_scale,hs]
      simp
    · rw [h,read_scale,hs]
      simp
  | some j =>
    have hlt := normSlot_lt g j hg
    let k : Fin 141 := ⟨j.val,hlt⟩
    have he : j = orbitIndex k := Fin.ext rfl
    have hchosen : g = chosen k := (normSlot_orbit g k).mp (he ▸ hg)
    simp [normalizedValues,hlt,hchosen,k]
end Normalized

section Full
def fullValues (A : ActionData (Germ K m)) (t h : Germ K m) :
    Fin 146 → Germ K m := fun j =>
  if hj : j.val < 144 then readSlot A ⟨j.val,hj⟩
  else if j = 144 then t else h

theorem fullValues_residue (A : ActionData (Germ K m)) (t h : Germ K m)
    (hm : ∀ g, ((A.matrix g).val).map (residue K m) = 1)
    (hs : ∀ s j, residue K m (A.scale s j).val = 1)
    (ht : residue K m t = 0) (hh : residue K m h = 0) :
    ∀ j, residue K m (fullValues K A t h j) = 0 := by
  intro j
  unfold fullValues
  split
  · exact read_residue K A hm hs _
  · split <;> assumption

theorem fullValues_slots (A : ActionData (Germ K m)) (t h : Germ K m) (g : Gen) :
    (fullSlot g).elim 0 (fullValues K A t h) = readSlot A g := by
  simp [fullSlot,fullValues,g.isLt]
end Full

section Surface
variable [CharZero K]

theorem substitute_chartFamily (slot : Gen → Option (Fin n)) (ti hi : Fin n)
    (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0)
    (z : Fin n → Germ K m) (hz : ∀ i, residue K m (z i) = 0)
    (A : ActionData (Germ K m))
    (hslots : ∀ g, (slot g).elim 0 z = readSlot A g)
    (ti' hi' : Fin m) (ht : z ti = param K m ti') (hh : z hi = param K m hi') :
    (chartFamily K slot ti hi c t₀ ht₀).map (substitute K z hz) =
      action (chartSurface K c t₀ ht₀ ti' hi') A.matrix A.scale := by
  rw [chartFamily,action_map]
  have hmatrix : (fun g => Units.map (substitute K z hz).mapMatrix.toMonoidHom
      (matrixUnit K slot g)) = A.matrix :=
    funext (substitute_matrix K slot z hz A hslots)
  have hscale : (fun s j => Units.map (substitute K z hz).toMonoidHom
      (scaleUnit K slot s j)) = A.scale := by
    funext s j
    exact substitute_scale K slot z hz A hslots s j
  rw [hmatrix,hscale]
  unfold chartSurface
  let f := substitute K z hz
  let d := surfaceDen K c t₀ ht₀ ti hi
  have ht' : f (tParam K t₀ ti) = tParam K t₀ ti' := by
    simp [tParam,f,ht]
  have hh' : f (param K n hi) = param K m hi' := by simp [f,hh]
  rw [actualSurface_map f c _ _ d (d.map f)]
  congr 1
  exact ht'
  exact hh'

end Surface
end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.substitute_chartFamily
