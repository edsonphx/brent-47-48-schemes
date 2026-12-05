import Brent.BinaryScheme.ConnectedSymmetry
import Brent.Paper2.DPS48Coordinates
import Mathlib.Tactic.NoncommRing

/-! A field-independent actual action in cyclic coordinates. The scalar
parameters are units; the product-one condition therefore also makes
sense over dual numbers and over F3. The output transpose is explicit. -/
namespace Brent.Paper2.SymmetryClassification.FieldAction
open Brent.BinaryScheme
open scoped BigOperators

abbrev Dec (R : Type*) := Decomposition R Vertex Term48
abbrev Mat (R : Type*) := Matrix Vertex Vertex R
abbrev Cyc (R : Type*) := Term48 → Fin 3 → Mat R

section Ring
variable {R : Type*} [CommRing R]

def cyc (d : Dec R) : Cyc R :=
  fun s m i j => if m = 0 then d.u s (i,j)
    else if m = 1 then d.v s (i,j) else d.w s (j,i)

def uncyc (X : Cyc R) : Dec R :=
  ⟨fun s a => X s 0 a.1 a.2, fun s a => X s 1 a.1 a.2,
    fun s a => X s 2 a.2 a.1⟩

theorem cyc_uncyc (X : Cyc R) : cyc (uncyc X) = X := by
  funext s m i j
  fin_cases m <;> rfl

theorem uncyc_cyc (d : Dec R) : uncyc (cyc d) = d := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  all_goals rcases a with ⟨i,j⟩; rfl

theorem cyc_injective : Function.Injective (cyc (R:=R)) :=
  Function.LeftInverse.injective uncyc_cyc

def transposeUnit (P : (Mat R)ˣ) : (Mat R)ˣ :=
  ⟨P.val.transpose, P.inv.transpose,
    by rw [← Matrix.transpose_mul]; simp,
    by rw [← Matrix.transpose_mul]; simp⟩

def connected (G : Fin 3 → (Mat R)ˣ) (l : Term48 → Fin 3 → Rˣ) :
    ConnectedAction R Vertex Term48 where
  P := transposeUnit (G 0)
  Q := transposeUnit (G 1)
  T := transposeUnit (G 2)
  l := fun s => l s 0
  m := fun s => l s 1

private theorem third_unit (l : Term48 → Fin 3 → Rˣ)
    (hl : ∀ s, ∏ m, l s m = 1) (s : Term48) :
    (l s 0)⁻¹ * (l s 1)⁻¹ = l s 2 := by
  have h := hl s
  rw [Fin.prod_univ_three] at h
  calc
    _ = ((l s 0)⁻¹ * (l s 1)⁻¹) * 1 := by rw [mul_one]
    _ = ((l s 0)⁻¹ * (l s 1)⁻¹) * (l s 0 * l s 1 * l s 2) := by rw [h]
    _ = l s 2 := by simp [mul_assoc,mul_left_comm,mul_comm]

private theorem id_matrix_unit (P : (Mat R)ˣ) :
    Units.map (RingHom.id R).mapMatrix.toMonoidHom P = P := by
  apply Units.ext
  ext i j
  rfl

private theorem id_scalar_unit (a : Rˣ) :
    Units.map (RingHom.id R).toMonoidHom a = a := by
  apply Units.ext
  rfl

def gauge (G : Fin 3 → (Mat R)ˣ) (l : Term48 → Fin 3 → Rˣ)
    (X : Cyc R) : Cyc R :=
  fun s m => (l s m : R) • ((G m : Mat R) * X s m *
    (↑((G (m+1))⁻¹) : Mat R))

theorem connected_cyc (G : Fin 3 → (Mat R)ˣ) (l : Term48 → Fin 3 → Rˣ)
    (hl : ∀ s, ∏ m, l s m = 1) (d : Dec R) :
    cyc ((connected G l).act (RingHom.id R) d) = gauge G l (cyc d) := by
  funext s m
  simp only [ConnectedAction.act,id_matrix_unit,id_scalar_unit]
  fin_cases m
  · ext i j
    change (l s 0 : R) * (((G 0 : Mat R).transpose).transpose *
      (fun i j => d.u s (i,j)) *
      ((↑((G 1)⁻¹) : Mat R).transpose).transpose) i j = _
    rw [Matrix.transpose_transpose,Matrix.transpose_transpose] <;> rfl
  · ext i j
    change (l s 1 : R) * (((G 1 : Mat R).transpose).transpose *
      (fun i j => d.v s (i,j)) *
      ((↑((G 2)⁻¹) : Mat R).transpose).transpose) i j = _
    rw [Matrix.transpose_transpose,Matrix.transpose_transpose] <;> rfl
  · have hmat :
        ((G 2 : Mat R) * cyc d s 2 * (↑((G 0)⁻¹) : Mat R)) =
          ((↑((G 0)⁻¹) : Mat R).transpose *
            (fun i j => d.w s (i,j)) * (G 2 : Mat R).transpose).transpose := by
      simp [cyc,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    have hs : (↑((l s 0)⁻¹) : R) * ↑((l s 1)⁻¹) = (l s 2 : R) :=
      congrArg (fun u : Rˣ => (u : R)) (third_unit l hl s)
    ext i j
    change (↑((l s 0)⁻¹) : R) * ↑((l s 1)⁻¹) *
      (((↑((G 0)⁻¹) : Mat R).transpose *
        (fun i j => d.w s (i,j)) * (G 2 : Mat R).transpose) j i) =
      (l s 2 : R) * ((G 2 : Mat R) * cyc d s 2 *
        (↑((G 0)⁻¹) : Mat R)) i j
    rw [hs,hmat]
    rfl

noncomputable def rotate (r : Fin 3) (d : Dec R) : Dec R :=
  if r=0 then d else if r=1 then
    (Brent.BinaryScheme.rotation (R:=R) (α:=Vertex) (ι:=Term48)).pullPoint d
  else
    (Brent.BinaryScheme.rotation (R:=R) (α:=Vertex) (ι:=Term48)).pullPoint
      ((Brent.BinaryScheme.rotation (R:=R) (α:=Vertex) (ι:=Term48)).pullPoint d)

theorem rotate_cyc (r : Fin 3) (d : Dec R) (s : Term48) (m : Fin 3) :
    cyc (rotate r d) s m = cyc d s (m+r) := by
  fin_cases r <;> fin_cases m <;> ext i j <;> rfl

theorem rotate_solves (r : Fin 3) (d : Dec R) (hd : d.Solves) :
    (rotate r d).Solves := by
  fin_cases r
  · exact hd
  · exact (Brent.BinaryScheme.rotation (R:=R) (α:=Vertex) (ι:=Term48)).pullPoint_solves d hd
  · exact (Brent.BinaryScheme.rotation (R:=R) (α:=Vertex) (ι:=Term48)).pullPoint_solves _
      ((Brent.BinaryScheme.rotation (R:=R) (α:=Vertex) (ι:=Term48)).pullPoint_solves d hd)

theorem rotate_inverse (r : Fin 3) (d : Dec R) : rotate (-r) (rotate r d) = d := by
  apply cyc_injective
  funext s m
  rw [rotate_cyc,rotate_cyc]
  simp [add_assoc]

theorem rotate_solves_iff (r : Fin 3) (d : Dec R) :
    (rotate r d).Solves ↔ d.Solves := by
  constructor
  · intro h
    have h' := rotate_solves (-r) _ h
    rwa [rotate_inverse] at h'
  · exact rotate_solves r d

noncomputable def permute (σ : Equiv.Perm Term48) (d : Dec R) : Dec R :=
  (Brent.BinaryScheme.termPermutation (R:=R) (α:=Vertex) σ.symm).pullPoint d

theorem permute_cyc (σ : Equiv.Perm Term48) (d : Dec R) (s : Term48) (m : Fin 3) :
    cyc (permute σ d) s m = cyc d (σ.symm s) m := by
  fin_cases m <;> ext i j <;> rfl

theorem permute_inverse (σ : Equiv.Perm Term48) (d : Dec R) :
    permute σ.symm (permute σ d) = d := by
  apply cyc_injective
  funext s m
  rw [permute_cyc,permute_cyc]
  simp

theorem permute_solves_iff (σ : Equiv.Perm Term48) (d : Dec R) :
    (permute σ d).Solves ↔ d.Solves := by
  constructor
  · intro h
    have h' := (Brent.BinaryScheme.termPermutation (R:=R) (α:=Vertex) σ).pullPoint_solves _ h
    change (permute σ.symm (permute σ d)).Solves at h'
    rwa [permute_inverse] at h'
  · exact (Brent.BinaryScheme.termPermutation (R:=R) (α:=Vertex) σ.symm).pullPoint_solves d

/-- Actual factor transformation, with source-indexed scalars and the
same destination-index convention as the manuscript. -/
def move (G : Fin 3 → (Mat R)ˣ) (l : Term48 → Fin 3 → Rˣ)
    (σ : Equiv.Perm Term48) (r : Fin 3) (d : Dec R) : Dec R :=
  uncyc (fun s m => (l (σ.symm s) m : R) • ((G m : Mat R) *
    cyc d (σ.symm s) (m+r) * (↑((G (m+1))⁻¹) : Mat R)))

theorem move_cyc (G : Fin 3 → (Mat R)ˣ) (l : Term48 → Fin 3 → Rˣ)
    (σ : Equiv.Perm Term48) (r : Fin 3) (d : Dec R) (s : Term48) (m : Fin 3) :
    cyc (move G l σ r d) s m =
      (l (σ.symm s) m : R) • ((G m : Mat R) *
        cyc d (σ.symm s) (m+r) * (↑((G (m+1))⁻¹) : Mat R)) := by
  unfold move
  rw [cyc_uncyc]

theorem move_actual (G : Fin 3 → (Mat R)ˣ) (l : Term48 → Fin 3 → Rˣ)
    (hl : ∀ s, ∏ m, l s m = 1) (σ : Equiv.Perm Term48) (r : Fin 3) (d : Dec R) :
    move G l σ r d =
      permute σ ((connected G l).act (RingHom.id R) (rotate r d)) := by
  apply cyc_injective
  funext s m
  rw [move_cyc,permute_cyc,connected_cyc G l hl]
  unfold gauge
  rw [rotate_cyc]

theorem move_solves_iff (G : Fin 3 → (Mat R)ˣ) (l : Term48 → Fin 3 → Rˣ)
    (hl : ∀ s, ∏ m, l s m = 1) (σ : Equiv.Perm Term48) (r : Fin 3) (d : Dec R) :
    (move G l σ r d).Solves ↔ d.Solves := by
  rw [move_actual G l hl,permute_solves_iff]
  let g := connected G l
  have h : ∀ x : Dec R, (g.act (RingHom.id R) x).Solves ↔ x.Solves := by
    intro x
    constructor
    · intro hx
      have hy := g.unact_solves (RingHom.id R) hx
      rwa [g.unact_act] at hy
    · exact g.act_solves (RingHom.id R)
  rw [h,rotate_solves_iff]

end Ring

section Linear
variable {K : Type*} [Field K]

def ofCoords (v : V48 → K) : Dec K :=
  ⟨fun s a => v (s,.u,a),fun s a => v (s,.v,a),fun s a => v (s,.w,a)⟩

theorem ofCoords_coordinates (d : Dec K) : ofCoords d.coordinates = d := rfl

theorem coordinates_ofCoords (v : V48 → K) : (ofCoords v).coordinates = v := by
  funext x
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

def coordCyc : (V48 → K) ≃ₗ[K] Cyc K where
  toFun v := cyc (ofCoords v)
  invFun X := (uncyc X).coordinates
  left_inv v := by rw [uncyc_cyc,coordinates_ofCoords]
  right_inv X := by rw [ofCoords_coordinates,cyc_uncyc]
  map_add' v w := by
    funext s m i j
    fin_cases m <;> rfl
  map_smul' a v := by
    funext s m i j
    fin_cases m <;> rfl

def shiftLinear (r : Fin 3) : Cyc K ≃ₗ[K] Cyc K where
  toFun X s m := X s (m+r)
  invFun X s m := X s (m-r)
  left_inv X := by funext s m; simp
  right_inv X := by funext s m; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def termLinear (σ : Equiv.Perm Term48) : Cyc K ≃ₗ[K] Cyc K where
  toFun X s m := X (σ.symm s) m
  invFun X s m := X (σ s) m
  left_inv X := by funext s m; simp
  right_inv X := by funext s m; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gaugeLinear (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ) :
    Cyc K ≃ₗ[K] Cyc K where
  toFun := gauge G l
  invFun X s m := (↑((l s m)⁻¹) : K) •
    ((↑((G m)⁻¹) : Mat K) * X s m * (G (m+1) : Mat K))
  left_inv X := by
    funext s m
    simp only [gauge,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    have hm :
      (↑((G m)⁻¹) : Mat K) *
        ((G m : Mat K) * X s m * (↑((G (m+1))⁻¹) : Mat K)) *
          (G (m+1) : Mat K) = X s m := by
      calc
        _ = ((↑((G m)⁻¹) : Mat K)*(G m : Mat K)) * X s m *
            ((↑((G (m+1))⁻¹) : Mat K)*(G (m+1) : Mat K)) := by noncomm_ring
        _ = _ := by simp
    rw [hm]
    simp
  right_inv X := by
    funext s m
    simp only [gauge,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    have hm :
      (G m : Mat K) *
        ((↑((G m)⁻¹) : Mat K) * X s m * (G (m+1) : Mat K)) *
          (↑((G (m+1))⁻¹) : Mat K) = X s m := by
      calc
        _ = ((G m : Mat K)*(↑((G m)⁻¹) : Mat K)) * X s m *
            ((G (m+1) : Mat K)*(↑((G (m+1))⁻¹) : Mat K)) := by noncomm_ring
        _ = _ := by simp
    rw [hm]
    simp
  map_add' X Y := by
    funext s m
    simp [gauge,Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' a X := by
    funext s m
    simp only [gauge,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    rw [mul_comm (l _ _ : K) a]

def moveLinear (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ)
    (σ : Equiv.Perm Term48) (r : Fin 3) : (V48 → K) ≃ₗ[K] (V48 → K) :=
  coordCyc.trans ((shiftLinear r).trans ((gaugeLinear G l).trans
    ((termLinear σ).trans coordCyc.symm)))

theorem moveLinear_cyc (G : Fin 3 → (Mat K)ˣ) (l : Term48 → Fin 3 → Kˣ)
    (σ : Equiv.Perm Term48) (r : Fin 3) (v : V48 → K) (s : Term48) (m : Fin 3) :
    cyc (ofCoords (moveLinear G l σ r v)) s m =
      (l (σ.symm s) m : K) • ((G m : Mat K) *
        cyc (ofCoords v) (σ.symm s) (m+r) * (↑((G (m+1))⁻¹) : Mat K)) := by
  change coordCyc (moveLinear G l σ r v) s m = _
  change coordCyc (coordCyc.symm (termLinear σ (gaugeLinear G l (shiftLinear r (coordCyc v))))) s m = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Linear
end Brent.Paper2.SymmetryClassification.FieldAction
