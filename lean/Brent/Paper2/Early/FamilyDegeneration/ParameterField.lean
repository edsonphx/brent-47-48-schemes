import Brent.Paper2.Early.FamilyDegeneration.SurfaceArc
import Brent.Paper2.Early.FamilyDegeneration.ClosureValuation

/-! Specializing pointwise parameter functions through the field
homomorphism constructed from a closure point. All inverses used
below are actual pointwise inverses on the parameter domain. -/
namespace Brent.Paper2.Early.FamilyDegeneration.ParameterField
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.Invariants
open Brent.Paper2.Early.FamilyDegeneration.ValuationFrame (Mat)
open Brent.Paper2.Early.FamilyDegeneration.GaugeArc
open scoped BigOperators

variable {P F K : Type*} [Field F] [Field K] (φ : (P → F) →+* K)

theorem value_ne (f : P → F) (hf : ∀ p, f p ≠ 0) : φ f ≠ 0 := by
  have e : f * (fun p => (f p)⁻¹) = 1 := by
    funext p
    exact mul_inv_cancel₀ (hf p)
  intro hz
  have h := congrArg φ e
  rw [map_mul,hz,zero_mul,map_one] at h
  exact zero_ne_one h

theorem value_mul (f g : P → F) : φ (fun p => f p*g p) = φ f*φ g :=
  map_mul φ f g

theorem value_div (f g : P → F) (hg : ∀ p, g p ≠ 0) :
    φ (fun p => f p/g p) = φ f/φ g := by
  apply (eq_div_iff (value_ne φ g hg)).2
  have e : (fun p => f p/g p)*g=f := by
    funext p
    exact div_mul_cancel₀ (f p) (hg p)
  have h := congrArg φ e
  rw [map_mul] at h
  exact h

theorem value_eval (x : P → F) (q : Coeffs) :
    φ (fun p => eval (x p) q) = eval (φ x) q := by
  induction q with
  | nil => exact map_zero φ
  | cons a q ih =>
    change φ ((a : P → F)+x*(fun p => eval (x p) q)) = _
    rw [map_add,map_mul,map_intCast,ih]
    rfl

theorem value_sum {I : Type*} (s : Finset I) (f : P → I → F) :
    φ (fun p => ∑ i ∈ s,f p i) = ∑ i ∈ s,φ (fun p => f p i) := by
  have e : (fun p => ∑ i ∈ s,f p i) = ∑ i ∈ s,(fun p => f p i) := by
    funext p
    simp only [Finset.sum_apply]
  rw [e,map_sum]

def matrixValue (A : P → Mat F) : Mat K :=
  fun i j => φ (fun p => A p i j)

theorem matrix_mul (A B : P → Mat F) :
    matrixValue φ (fun p => A p*B p) = matrixValue φ A * matrixValue φ B := by
  ext i j
  simp only [matrixValue,Matrix.mul_apply]
  rw [value_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact value_mul φ _ _

theorem matrix_smul (a : P → F) (A : P → Mat F) :
    matrixValue φ (fun p => a p • A p) = φ a • matrixValue φ A := by
  ext i j
  exact value_mul φ _ _

theorem matrix_one : matrixValue φ (fun _ => (1 : Mat F)) = 1 := by
  ext i j
  by_cases e : i=j
  · subst j
    simp only [matrixValue,Matrix.one_apply,if_true]
    exact map_one φ
  · simp only [matrixValue,Matrix.one_apply,e,if_false]
    exact map_zero φ

def gaugeValue (A : P → (Mat F)ˣ) : (Mat K)ˣ where
  val := matrixValue φ (fun p => (A p : Mat F))
  inv := matrixValue φ (fun p => (↑(A p)⁻¹ : Mat F))
  val_inv := by
    rw [← matrix_mul]
    have e : (fun p => (A p : Mat F)*(↑(A p)⁻¹ : Mat F)) = fun _ => 1 := by
      funext p
      exact Units.mul_inv (A p)
    rw [e,matrix_one]
  inv_val := by
    rw [← matrix_mul]
    have e : (fun p => (↑(A p)⁻¹ : Mat F)*(A p : Mat F)) = fun _ => 1 := by
      funext p
      exact Units.inv_mul (A p)
    rw [e,matrix_one]

theorem value_act (G : P → Fin 3 → (Mat F)ˣ) (l : P → Fin 48 → Fin 3 → F)
    (X : P → Cyclic F) (s : Fin 48) (m : Fin 3) :
    matrixValue φ (fun p => act (G p) (l p) (X p) s m) =
    act (fun j => gaugeValue φ (fun p => G p j))
      (fun s j => φ (fun p => l p s j))
      (fun s j => matrixValue φ (fun p => X p s j)) s m := by
  unfold act
  rw [matrix_smul,matrix_mul,matrix_mul]
  rfl

theorem value_product (l : P → Fin 48 → Fin 3 → F)
    (hl : ∀ p s, ∏ m, l p s m=1) (s : Fin 48) :
    ∏ m, φ (fun p => l p s m)=1 := by
  rw [Fin.prod_univ_three]
  have e : (fun p => l p s 0)*(fun p => l p s 1)*(fun p => l p s 2)=1 := by
    funext p
    have h := hl p s
    rwa [Fin.prod_univ_three] at h
  have he := congrArg φ e
  rwa [map_mul,map_mul,map_one] at he

theorem value_cyclic (D : Family) (t : P → F) (hd : ∀ p, eval (t p) D.den ≠ 0)
    (s : Fin 48) (m : Fin 3) :
    matrixValue φ (fun p => cyclicPoint D (t p) s m) =
      cyclicPoint D (φ t) s m := by
  ext i j
  change φ (fun p => eval (t p) (cyclicFactor D m i j s)/eval (t p) D.den) = _
  rw [value_div φ _ _ hd,value_eval,value_eval]
  rfl

theorem value_flat (X : P → Mat F) (m : Fin 3) (a : Fin 16) :
    flat m (matrixValue φ X) a = φ (fun p => flat m (X p) a) := by
  by_cases hm : m=2 <;> simp [flat,hm,matrixValue]

def decValue (D : P → Dec F) : Dec K where
  u s a := φ (fun p => (D p).u s a)
  v s a := φ (fun p => (D p).v s a)
  w s a := φ (fun p => (D p).w s a)

theorem dec_point (D : Family) (t : P → F) (hd : ∀ p, eval (t p) D.den ≠ 0) :
    decValue φ (fun p => point D (t p)) = point D (φ t) := by
  apply point_eq
  · intro s a
    change φ (fun p => eval (t p) (D.u a s)/eval (t p) D.den)=_
    rw [value_div φ _ _ hd,value_eval,value_eval]
    rfl
  · intro s a
    change φ (fun p => eval (t p) (D.v a s)/eval (t p) D.den)=_
    rw [value_div φ _ _ hd,value_eval,value_eval]
    rfl
  · intro s a
    change φ (fun p => eval (t p) (D.w a s)/eval (t p) D.den)=_
    rw [value_div φ _ _ hd,value_eval,value_eval]
    rfl

theorem dec_patch (S : Finset Terms) (D E : P → Dec F) :
    decValue φ (fun p => patch S (D p) (E p)) =
      patch S (decValue φ D) (decValue φ E) := by
  apply point_eq <;> intro s a <;> by_cases hs : s ∈ S <;> simp [decValue,patch,hs]

theorem dec_scale (D : P → Dec F) (v w : P → Terms → F) :
    decValue φ (fun p => scalePair (v p) (w p) (D p)) =
      scalePair (fun s => φ (fun p => v p s)) (fun s => φ (fun p => w p s)) (decValue φ D) := by
  apply point_eq
  · intro s a; rfl
  · intro s a; exact value_mul φ _ _
  · intro s a; exact value_mul φ _ _

def mapsValue (M : P → LinearMaps F) : LinearMaps K where
  u a b := φ (fun p => (M p).u a b)
  v a b := φ (fun p => (M p).v a b)
  w a b := φ (fun p => (M p).w a b)

theorem dec_maps (M : P → LinearMaps F) (D : P → Dec F) :
    decValue φ (fun p => applyMaps (M p) (D p)) =
      applyMaps (mapsValue φ M) (decValue φ D) := by
  apply point_eq
  · intro s a
    change φ (fun p => ∑ i : Entry, (M p).u a i*(D p).u s i)=_
    rw [value_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact value_mul φ _ _
  · intro s a
    change φ (fun p => ∑ i : Entry, (M p).v a i*(D p).v s i)=_
    rw [value_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact value_mul φ _ _
  · intro s a
    change φ (fun p => ∑ i : Entry, (M p).w a i*(D p).w s i)=_
    rw [value_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact value_mul φ _ _

theorem dec_cyclic (D : P → Dec F) (s : Fin 48) (m : Fin 3) :
    matrixValue φ (fun p => FixedWords.cyclicOfDec (D p) s m) =
      FixedWords.cyclicOfDec (decValue φ D) s m := by
  ext i j
  fin_cases m <;> rfl

section Surface
open Brent.Paper2.Early.FamilyDegeneration.CrossTransport
variable [CharZero F] [CharZero K]

theorem value_polyMap (D : InverseData) (C : InverseCertified D)
    (t : P → F) (ht : ∀ p, t p ≠ 0) (a b : Entry) :
    φ (fun p => D.map.at (t p) a b) = D.map.at (φ t) a b := by
  unfold PolyMap.at
  rw [value_div φ _ _ (fun p => den_ne D C (t p) (ht p)),value_eval,value_eval]

theorem value_weight (w : Weight) (t : P → F) (ht : ∀ p, t p ≠ 0) :
    φ (fun p => w.at (t p)) = w.at (φ t) := by
  unfold Weight.at
  rw [value_div φ _ _ (fun p => Weight.den_ne w (t p) (ht p)),value_eval,value_eval]

theorem value_transport (c : Fin 4) (t : P → F) (ht : ∀ p, t p ≠ 0) :
    mapsValue φ (fun p => SurfaceArc.transport c (t p)) = SurfaceArc.transport c (φ t) := by
  unfold mapsValue SurfaceArc.transport
  congr 1
  · funext a b
    exact value_polyMap φ _ ((SurfaceArc.certified c).maps 0) t ht a b
  · funext a b
    exact value_polyMap φ _ ((SurfaceArc.certified c).maps 1) t ht a b
  · funext a b
    exact value_polyMap φ _ ((SurfaceArc.certified c).maps 2) t ht a b

theorem dec_surface (c : Fin 4) (t h : P → F) (ht : ∀ p, t p ≠ 0)
    (hd : ∀ p, eval (h p) (SurfaceArc.data c).chart.family.den ≠ 0) :
    decValue φ (fun p => SurfaceArc.surface c (t p) (h p)) =
      SurfaceArc.surface c (φ t) (φ h) := by
  have hbase : ∀ p, eval (t p) Frames.family.den ≠ 0 :=
    fun p => Frames.denominator_ne (t p) (ht p) (by norm_num)
  have hv : (fun s => φ (fun p => (SurfaceArc.correction c s).at (t p))) =
      fun s => (SurfaceArc.correction c s).at (φ t) := by
    funext s
    exact value_weight φ _ t ht
  have hw : (fun s => φ (fun p => (SurfaceArc.correction c s).inv.at (t p))) =
      fun s => (SurfaceArc.correction c s).inv.at (φ t) := by
    funext s
    exact value_weight φ _ t ht
  unfold SurfaceArc.surface
  rw [dec_patch,dec_scale,dec_maps,dec_point φ _ t hbase,
    dec_point φ _ h hd,value_transport φ c t ht,hv,hw]

theorem value_surface (c : Fin 4) (t h : P → F) (ht : ∀ p, t p ≠ 0)
    (hd : ∀ p, eval (h p) (SurfaceArc.data c).chart.family.den ≠ 0)
    (s : Fin 48) (m : Fin 3) :
    matrixValue φ (fun p => SurfaceArc.table c (t p) (h p) s m) =
      SurfaceArc.table c (φ t) (φ h) s m := by
  unfold SurfaceArc.table
  rw [dec_cyclic,dec_surface φ c t h ht hd]

end Surface
end Brent.Paper2.Early.FamilyDegeneration.ParameterField
