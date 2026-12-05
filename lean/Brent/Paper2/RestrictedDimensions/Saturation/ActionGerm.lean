import Brent.Paper2.RestrictedDimensions.Saturation.SurfaceGerm
import Brent.Paper2.RestrictedDimensions.OrbitNormalization
import Brent.Paper2.RestrictedTangents.Transverse.KnownSpace

/-! Both the full 146-parameter group/surface chart and the normalized
143-parameter chart are genuine algebraic germs. The three removed
coordinates are G_2(3,3) and the two rescalings of term 47 (zero-based).
This matches the independently certified 141 orbit generators. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

abbrev Gen := Orbit.Generator 48
abbrev V := Variable (Fin 4) (Fin 48)

def matrixSlot (g : Fin 3) (a b : Fin 4) : Gen :=
  ⟨16*g.val+4*a.val+b.val,by omega⟩

def scaleSlot (s : Terms) (m : Fin 2) : Gen :=
  ⟨48+2*s.val+m.val,by omega⟩

def chosen (i : Fin 141) : Gen :=
  if i.val < 47 then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

def normSlot (g : Gen) : Option (Fin 143) :=
  if h : g.val < 47 then some ⟨g.val,by omega⟩
  else if h : 48 ≤ g.val ∧ g.val < 142 then some ⟨g.val-1,by omega⟩
  else none

def fullSlot (g : Gen) : Option (Fin 146) :=
  some ⟨g.val,by omega⟩

def orbitIndex (i : Fin 141) : Fin 143 := ⟨i.val,by omega⟩
def tIndex : Fin 143 := 141
def hIndex : Fin 143 := 142

theorem chosen_quarter : chosen = RestrictedTangents.Transverse.Quarter.directions := by
  funext i
  exact (show ∀ j : Fin 141, chosen j = RestrictedTangents.Transverse.Quarter.directions j from
    by decide +kernel) i

theorem chosen_two : chosen = RestrictedTangents.Transverse.Two.directions := by
  funext i
  exact (show ∀ j : Fin 141, chosen j = RestrictedTangents.Transverse.Two.directions j from
    by decide +kernel) i

theorem normSlot_orbit (g : Gen) (i : Fin 141) :
    normSlot g = some (orbitIndex i) ↔ g = chosen i := by
  unfold normSlot chosen orbitIndex
  split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem normSlot_no_t (g : Gen) : normSlot g ≠ some tIndex := by
  unfold normSlot tIndex
  split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem normSlot_no_h (g : Gen) : normSlot g ≠ some hIndex := by
  unfold normSlot hIndex
  split_ifs <;> simp [Fin.ext_iff] <;> omega

theorem matrixSlot_omitted : normSlot (matrixSlot 2 3 3) = none := by decide

theorem scaleSlot_omitted (m : Fin 2) : normSlot (scaleSlot 47 m) = none := by
  fin_cases m <;> decide

variable (K : Type) [Field K] {n : Nat}

def slotParam (slot : Gen → Option (Fin n)) (g : Gen) : Germ K n :=
  (slot g).elim 0 (param K n)

@[simp] theorem residue_slotParam (slot : Gen → Option (Fin n)) (g : Gen) :
    residue K n (slotParam K slot g) = 0 := by
  unfold slotParam
  cases slot g <;> simp

def chartMatrix (slot : Gen → Option (Fin n)) (g : Fin 3) :
    Matrix (Fin 4) (Fin 4) (Germ K n) :=
  fun a b => (1 : Matrix (Fin 4) (Fin 4) (Germ K n)) a b +
    slotParam K slot (matrixSlot g a b)

theorem chartMatrix_residue (slot : Gen → Option (Fin n)) (g : Fin 3) :
    (chartMatrix K slot g).map (residue K n) = 1 := by
  ext a b
  simp [chartMatrix,Matrix.one_apply,apply_ite (residue K n)]

theorem chartMatrix_unit (slot : Gen → Option (Fin n)) (g : Fin 3) :
    IsUnit (chartMatrix K slot g) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_residue_ne_zero K n
  rw [RingHom.map_det,RingHom.mapMatrix_apply,chartMatrix_residue,Matrix.det_one]
  exact one_ne_zero

def matrixUnit (slot : Gen → Option (Fin n)) (g : Fin 3) :
    (Matrix (Fin 4) (Fin 4) (Germ K n))ˣ :=
  (chartMatrix_unit K slot g).unit

theorem matrixUnit_val (slot : Gen → Option (Fin n)) (g : Fin 3) :
    (matrixUnit K slot g).val = chartMatrix K slot g :=
  IsUnit.unit_spec _

def chartScale (slot : Gen → Option (Fin n)) (s : Terms) (m : Fin 2) :
    Germ K n := 1 + slotParam K slot (scaleSlot s m)

theorem chartScale_unit (slot : Gen → Option (Fin n)) (s : Terms) (m : Fin 2) :
    IsUnit (chartScale K slot s m) :=
  isUnit_of_residue_ne_zero K n (by simp [chartScale])

def scaleUnit (slot : Gen → Option (Fin n)) (s : Terms) (m : Fin 2) :
    (Germ K n)ˣ := (chartScale_unit K slot s m).unit

theorem scaleUnit_val (slot : Gen → Option (Fin n)) (s : Terms) (m : Fin 2) :
    (scaleUnit K slot s m).val = chartScale K slot s m :=
  IsUnit.unit_spec _

theorem matrixUnit_residue (slot : Gen → Option (Fin n)) (g : Fin 3) :
    Units.map (residue K n).mapMatrix.toMonoidHom (matrixUnit K slot g) = 1 := by
  apply Units.ext
  change (matrixUnit K slot g).val.map (residue K n) = 1
  rw [matrixUnit_val,chartMatrix_residue]

theorem scaleUnit_residue (slot : Gen → Option (Fin n)) (s : Terms) (m : Fin 2) :
    Units.map (residue K n).toMonoidHom (scaleUnit K slot s m) = 1 := by
  apply Units.ext
  change residue K n (scaleUnit K slot s m).val = 1
  rw [scaleUnit_val]
  simp [chartScale]

def action {R : Type*} [CommRing R] (p : Dec R)
    (M : Fin 3 → (Matrix (Fin 4) (Fin 4) R)ˣ) (l : Terms → Fin 2 → Rˣ) : Dec R :=
  (p.changeBasis (M 0) (M 1) (M 2)).rescale (fun s => l s 0) (fun s => l s 1)

theorem action_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Dec R) (M : Fin 3 → (Matrix (Fin 4) (Fin 4) R)ˣ)
    (l : Terms → Fin 2 → Rˣ) :
    (action p M l).map f =
      action (p.map f) (fun g => Units.map f.mapMatrix.toMonoidHom (M g))
        (fun s m => Units.map f.toMonoidHom (l s m)) := by
  rw [action,Decomposition.map_rescale,Decomposition.map_changeBasis]
  rfl

theorem action_identity {R : Type*} [CommRing R] (p : Dec R) :
    action p (fun _ => 1) (fun _ _ => 1) = p := by
  unfold action
  rw [Decomposition.changeBasis_identity]
  apply point_eq <;> intro s a <;> simp [Decomposition.rescale]

theorem action_solves {R : Type*} [CommRing R] (p : Dec R) (hp : p.Solves)
    (M : Fin 3 → (Matrix (Fin 4) (Fin 4) R)ˣ) (l : Terms → Fin 2 → Rˣ) :
    (action p M l).Solves :=
  (hp.solves_changeBasis (M 0) (M 1) (M 2)).solves_rescale _ _

section Surface
variable [CharZero K]

def tParam (t₀ : K) (i : Fin n) : Germ K n :=
  algebraMap K (Germ K n) t₀ + param K n i

@[simp] theorem tParam_residue (t₀ : K) (i : Fin n) :
    residue K n (tParam K t₀ i) = t₀ := by simp [tParam]

def surfaceDen (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0) (i j : Fin n) :
    Denominators c (tParam K t₀ i) (param K n j) :=
  germDenominators_marked K c _ _ t₀ ht₀ (by simp) (by simp)

def chartSurface (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0) (i j : Fin n) :
    Dec (Germ K n) :=
  actualSurface c (tParam K t₀ i) (param K n j) (surfaceDen K c t₀ ht₀ i j)

def chartFamily (slot : Gen → Option (Fin n)) (ti hi : Fin n)
    (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0) : Dec (Germ K n) :=
  action (chartSurface K c t₀ ht₀ ti hi) (matrixUnit K slot) (scaleUnit K slot)

theorem chartFamily_solves (slot : Gen → Option (Fin n)) (ti hi : Fin n)
    (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0) :
    (chartFamily K slot ti hi c t₀ ht₀).Solves :=
  action_solves _ (surface_solves_germ K _ _ _ _) _ _

theorem chartFamily_residue (slot : Gen → Option (Fin n)) (ti hi : Fin n)
    (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0) :
    (chartFamily K slot ti hi c t₀ ht₀).map (residue K n) =
      point Lwh.family t₀ := by
  rw [chartFamily,action_map]
  have hp : (chartSurface K c t₀ ht₀ ti hi).map (residue K n) =
      point Lwh.family t₀ :=
    germSurface_residue K _ _ _ _ t₀ ht₀ (by simp) (by simp)
  rw [hp]
  simp only [matrixUnit_residue,scaleUnit_residue,action_identity]

def normalizedFamily (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0) :
    Dec (Germ K 143) :=
  chartFamily K normSlot tIndex hIndex c t₀ ht₀

def fullFamily (c : Fin 4) (t₀ : K) (ht₀ : t₀ ≠ 0) :
    Dec (Germ K 146) :=
  chartFamily K fullSlot 144 145 c t₀ ht₀

end Surface
end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.chartFamily_solves
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.chartFamily_residue
