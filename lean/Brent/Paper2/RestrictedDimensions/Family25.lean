import Brent.Paper2.RestrictedDimensions.RestrictedGerm
import Mathlib.RingTheory.Localization.FractionRing

/-! The exact fixed-t curve with 24 independent rescaling parameters.
All rational-function denominators are units at the origin of the affine
germ. The tensor identity is checked in its fraction field using RATIONAL_FAMILIES,
then reflected along the injective localization map. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open scoped BigOperators
noncomputable section

def chartData (c : Fin 4) : Family :=
  ![Chart1.family,Chart2.family,Chart3.family,Chart4.family] c

theorem chartData_den (c : Fin 4) : (chartData c).den = chartDen c := by
  fin_cases c <;> rfl

def transportAt {K : Type*} [Field K] (c : Fin 4) (t : K) : LinearMaps K :=
  ![Surface1.maps t,Surface2.maps t,Surface3.maps t,Surface4.maps t] c

def weight (c : Fin 4) (s : Terms) : Weight :=
  ![Surface1.correction s,Surface2.correction s,
    Surface3.correction s,Surface4.correction s] c

def rawSurface {K : Type*} [Field K] (c : Fin 4) (t h : K) : Dec K :=
  scalePair (fun s => (weight c s).at t) (fun s => (weight c s).inv.at t)
    (applyMaps (transportAt c t) (point (chartData c) h))

theorem surface_formula {K : Type*} [Field K] [CharZero K]
    (c : Fin 4) (t h : K) :
    surface c t h = patch (support c) (point Lwh.family t) (rawSurface c t h) := by
  fin_cases c <;> rfl

theorem active_mem (c : Fin 4) (s : Fin 12) : active c s ∈ support c := by
  rw [← active_image]
  exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩

theorem restrict_patch {R : Type*} (c : Fin 4) (p q : Dec R) :
    restrict c (patch (support c) p q) = restrict c q := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a <;>
    simp [restrict,patch,active_mem]

theorem restrict_surface_active {K : Type*} [Field K] [CharZero K]
    (c : Fin 4) (t h : K) :
    restrict c (surface c t h) = restrict c (rawSurface c t h) := by
  rw [surface_formula,restrict_patch]

theorem eval_hom {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (t : R) (q : Coeffs) :
    f (eval t q) = eval (f t) q := by
  induction q with
  | nil => simp [eval]
  | cons a q ih => simp [eval,ih]

def mapLinear {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (M : LinearMaps R) : LinearMaps A :=
  ⟨fun a b => f (M.u a b),fun a b => f (M.v a b),fun a b => f (M.w a b)⟩

theorem mapLinear_comp {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B) (M : LinearMaps R) :
    mapLinear g (mapLinear f M) = mapLinear (g.comp f) M := rfl

theorem map_applyMaps {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (M : LinearMaps R) (P : Dec R) :
    (applyMaps M P).map f = applyMaps (mapLinear f M) (P.map f) := by
  apply point_eq <;> intro s a <;> simp [applyMaps,mapLinear,Decomposition.map,map_sum]

theorem map_scalePair {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (v w : Terms → R) (P : Dec R) :
    (scalePair v w P).map f =
      scalePair (f ∘ v) (f ∘ w) (P.map f) := by
  apply point_eq <;> intro s a <;> simp [scalePair,Decomposition.map]

theorem map_restrict {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (c : Fin 4) (P : Dec R) :
    (restrict c P).map f = restrict c (P.map f) := rfl

theorem map_transportAt {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (c : Fin 4) (t : K) :
    mapLinear f (transportAt c t) = transportAt c (f t) := by
  fin_cases c
  · change mapLinear f (Surface1.maps t) = Surface1.maps (f t)
    unfold mapLinear Surface1.maps
    congr 1 <;> funext a b <;> simp [PolyMap.at,eval_hom]
  · change mapLinear f (Surface2.maps t) = Surface2.maps (f t)
    unfold mapLinear Surface2.maps
    congr 1 <;> funext a b <;> simp [PolyMap.at,eval_hom]
  · change mapLinear f (Surface3.maps t) = Surface3.maps (f t)
    unfold mapLinear Surface3.maps
    congr 1 <;> funext a b <;> simp [PolyMap.at,eval_hom]
  · change mapLinear f (Surface4.maps t) = Surface4.maps (f t)
    unfold mapLinear Surface4.maps
    congr 1 <;> funext a b <;> simp [PolyMap.at,eval_hom]

theorem map_weightAt {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (w : Weight) (t : K) :
    f (w.at t) = w.at (f t) := by
  simp [Weight.at,eval_hom]

/-- The original chart over any coefficient ring where its denominator
is a unit. This definition uses genuine localization denominators. -/
def unitPoint {R : Type*} [CommRing R] (D : Family) (h : R)
    (hd : IsUnit (eval h D.den)) : Dec R :=
  ⟨fun s a => eval h (D.u a s) * (↑hd.unit⁻¹ : R),
   fun s a => eval h (D.v a s) * (↑hd.unit⁻¹ : R),
   fun s a => eval h (D.w a s) * (↑hd.unit⁻¹ : R)⟩

theorem unitPoint_den_ne {R L : Type*} [CommRing R] [Field L]
    (f : R →+* L) (D : Family) (h : R) (hd : IsUnit (eval h D.den)) :
    eval (f h) D.den ≠ 0 := by
  rw [← eval_hom]
  exact (hd.map f).ne_zero

theorem unitPoint_map_field {R L : Type*} [CommRing R] [Field L]
    (f : R →+* L) (D : Family) (h : R) (hd : IsUnit (eval h D.den)) :
    (unitPoint D h hd).map f = point D (f h) := by
  have hu : f (↑hd.unit⁻¹ : R) * eval (f h) D.den = 1 := by
    rw [← eval_hom,← hd.unit_spec,← map_mul,Units.inv_mul,map_one]
  have hz := unitPoint_den_ne f D h hd
  have hinv : f (↑hd.unit⁻¹ : R) = (eval (f h) D.den)⁻¹ := by
    calc
      _ = f (↑hd.unit⁻¹ : R) * eval (f h) D.den * (eval (f h) D.den)⁻¹ := by
        rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]
      _ = _ := by rw [hu,one_mul]
  apply point_eq <;> intro s a <;>
    simp [unitPoint,Decomposition.map,point,eval_hom,hinv,div_eq_mul_inv]

/-- The twelve moving summands of RATIONAL_FAMILIES's original transported chart,
with the fixed t-data mapped into the coefficient ring. -/
def liftedCurve {K R : Type*} [Field K] [CommRing R]
    (c : Fin 4) (t : K) (f : K →+* R) (h : R)
    (hd : IsUnit (eval h (chartData c).den)) :
    Decomposition R (Fin 4) (Fin 12) :=
  restrict c (scalePair (fun s => f ((weight c s).at t))
    (fun s => f ((weight c s).inv.at t))
    (applyMaps (mapLinear f (transportAt c t)) (unitPoint (chartData c) h hd)))

theorem liftedCurve_map_field {K R L : Type*} [Field K] [CommRing R]
    [Field L] [CharZero L] (c : Fin 4) (t : K) (f : K →+* R)
    (g : R →+* L) (h : R) (hd : IsUnit (eval h (chartData c).den)) :
    (liftedCurve c t f h hd).map g =
      restrict c (surface c ((g.comp f) t) (g h)) := by
  rw [liftedCurve,map_restrict,map_scalePair,map_applyMaps,mapLinear_comp,
    map_transportAt,unitPoint_map_field,restrict_surface_active]
  unfold rawSurface
  have hv : g ∘ (fun s => f ((weight c s).at t)) =
      (fun s => (weight c s).at ((g.comp f) t)) := by
    funext s
    exact map_weightAt (g.comp f) _ t
  have hw : g ∘ (fun s => f ((weight c s).inv.at t)) =
      (fun s => (weight c s).inv.at ((g.comp f) t)) := by
    funext s
    exact map_weightAt (g.comp f) _ t
  rw [hv,hw]

theorem specialParameter_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (i : Fin 2) :
    f (specialParameter (K:=K) i) = specialParameter (K:=L) i := by
  fin_cases i <;> simp [specialParameter]

theorem restrictedPoint_map {K L : Type*} [Field K] [Field L]
    [CharZero K] [CharZero L] (f : K →+* L) (i : Fin 2) (c : Fin 4) :
    (restrictedPoint (K:=K) i c).map f = restrictedPoint (K:=L) i c := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a <;>
    simp [restrictedPoint,marked,restrict,point,Decomposition.map,eval_hom,specialParameter_map]

section Germ
variable (K : Type) [Field K] [CharZero K]

theorem chartDen_zero (c : Fin 4) : eval (0 : K) (chartData c).den ≠ 0 := by
  fin_cases c <;> norm_num [chartData,Chart1.family,Chart2.family,Chart3.family,Chart4.family,eval]

theorem germDen_unit (c : Fin 4) :
    IsUnit (eval (param K 25 0) (chartData c).den) := by
  apply isUnit_of_residue_ne_zero K 25
  rw [eval_hom,residue_param]
  exact chartDen_zero K c

def curveGerm (i : Fin 2) (c : Fin 4) : Decomposition (Germ K 25) (Fin 4) (Fin 12) :=
  liftedCurve c (specialParameter (K:=K) i) (algebraMap K (Germ K 25))
    (param K 25 0) (germDen_unit K c)

theorem curveGerm_tensor (i : Fin 2) (c : Fin 4) (a b d : Entry) :
    (curveGerm K i c).entry a b d =
      algebraMap K (Germ K 25) ((restrictedPoint (K:=K) i c).entry a b d) := by
  let R := Germ K 25
  let L := FractionRing R
  let f : K →+* R := algebraMap K R
  let g : R →+* L := algebraMap R L
  apply IsFractionRing.injective R L
  change g ((curveGerm K i c).entry a b d) =
    g (f ((restrictedPoint (K:=K) i c).entry a b d))
  rw [← Decomposition.entry_map]
  have hmap : (curveGerm K i c).map g =
      restrict c (surface c (specialParameter (K:=L) i) (g (param K 25 0))) := by
    rw [curveGerm,liftedCurve_map_field,specialParameter_map]
  rw [hmap]
  have hh : eval (g (param K 25 0)) (chartDen c) ≠ 0 := by
    rw [← chartData_den]
    exact unitPoint_den_ne g _ _ (germDen_unit K c)
  rw [restricted_surface_tensor i c _ hh]
  rw [← restrictedPoint_map (g.comp f) i c,Decomposition.entry_map]
  rfl

theorem curveGerm_residue (i : Fin 2) (c : Fin 4) :
    (curveGerm K i c).map (residue K 25) = restrictedPoint (K:=K) i c := by
  rw [curveGerm,liftedCurve_map_field,specialParameter_map,residue_param,
    surface_zero c _ (specialParameter_ne i)]
  rfl

/-- Index 0 is the curve; the other 24 indices are independent summand
rescalings. No rescaling is performed on any external summand. -/
def scaleIndex (s : Fin 12) (m : Fin 2) : Fin 25 :=
  ⟨1+2*s.val+m.val,by omega⟩

def scaleGerm (s : Fin 12) (m : Fin 2) : (Germ K 25)ˣ :=
  (isUnit_of_residue_ne_zero K 25
    (show residue K 25 (1+param K 25 (scaleIndex s m)) ≠ 0 by simp)).unit

theorem scaleGerm_val (s : Fin 12) (m : Fin 2) :
    ((scaleGerm K s m : (Germ K 25)ˣ) : Germ K 25) =
      1+param K 25 (scaleIndex s m) := IsUnit.unit_spec _

theorem scaleGerm_residue (s : Fin 12) (m : Fin 2) :
    Units.map (residue K 25).toMonoidHom (scaleGerm K s m) = 1 := by
  apply Units.ext
  change residue K 25 ((scaleGerm K s m : (Germ K 25)ˣ) : Germ K 25) = 1
  rw [scaleGerm_val]
  simp

def family25 (i : Fin 2) (c : Fin 4) :
    Decomposition (Germ K 25) (Fin 4) (Fin 12) :=
  (curveGerm K i c).rescale (fun s => scaleGerm K s 0) (fun s => scaleGerm K s 1)

theorem rescale_entry {R : Type*} [CommRing R]
    (p : Decomposition R (Fin 4) (Fin 12)) (l m : Fin 12 → Rˣ) (a b c : Entry) :
    (p.rescale l m).entry a b c = p.entry a b c := by
  apply Finset.sum_congr rfl
  intro s _
  change ((l s).val * p.u s a) * ((m s).val * p.v s b) *
    (↑((l s)⁻¹) * ↑((m s)⁻¹) * p.w s c) = _
  calc
    _ = ((l s).val * ↑((l s)⁻¹)) * ((m s).val * ↑((m s)⁻¹)) *
        (p.u s a * p.v s b * p.w s c) := by ring
    _ = _ := by simp

theorem family25_tensor (i : Fin 2) (c : Fin 4) (a b d : Entry) :
    (family25 K i c).entry a b d =
      algebraMap K (Germ K 25) ((restrictedPoint (K:=K) i c).entry a b d) := by
  rw [family25,rescale_entry,curveGerm_tensor]

theorem family25_residue (i : Fin 2) (c : Fin 4) :
    (family25 K i c).map (residue K 25) = restrictedPoint (K:=K) i c := by
  rw [family25,Decomposition.map_rescale,curveGerm_residue]
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a <;>
    simp [Decomposition.rescale,scaleGerm_residue]

theorem family25_base (i : Fin 2) (c : Fin 4) (x : RestrictedVariable) :
    residue K 25 ((family25 K i c).coordinates x) =
      (restrictedPoint (K:=K) i c).coordinates x := by
  have he := congrArg (fun p : Decomposition K (Fin 4) (Fin 12) => p.coordinates x)
    (family25_residue K i c)
  rcases x with ⟨s,m,a⟩
  cases m <;> exact he

/-- The constructed exact family yields the lower bound once its
actual first derivatives are proved independent. -/
theorem special_restricted_dimension_lower_of_independence
    (i : Fin 2) (c : Fin 4)
    (hli : LinearIndependent K (restrictedDerivative (family25 K i c)).row) :
    (25 : WithBot ℕ∞) ≤ ringKrullDim (RestrictedLocalRing (restrictedPoint (K:=K) i c)) :=
  restricted_lower_of_independent _ _ (family25_tensor K i c) (family25_base K i c) hli

end Germ
end
end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.liftedCurve_map_field
#print axioms Brent.Paper2.RestrictedDimensions.curveGerm_tensor
#print axioms Brent.Paper2.RestrictedDimensions.family25_tensor
#print axioms Brent.Paper2.RestrictedDimensions.family25_base
#print axioms Brent.Paper2.RestrictedDimensions.special_restricted_dimension_lower_of_independence
