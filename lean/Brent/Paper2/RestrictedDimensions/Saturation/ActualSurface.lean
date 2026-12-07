import Brent.Paper2.RestrictedDimensions.Family25
import Brent.Paper2.RestrictedTangents.Transverse.Rows

/-! The original two-parameter transported surfaces over a commutative
ring, with all displayed denominators required to be units. These are
actual algebraic families, not first-order approximations. This permits
specialization to affine germs and dual numbers with one definition. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

def polyMap (c : Fin 4) (m : Mode) : PolyMap :=
  match m with
  | .u => ![Surface1.uMap,Surface2.uMap,Surface3.uMap,Surface4.uMap] c
  | .v => ![Surface1.vMap,Surface2.vMap,Surface3.vMap,Surface4.vMap] c
  | .w => ![Surface1.wMap,Surface2.wMap,Surface3.wMap,Surface4.wMap] c

theorem polyMap_binding {K : Type*} [Field K] (c : Fin 4) (t : K) :
    transportAt c t =
      ⟨(polyMap c .u).at t,(polyMap c .v).at t,(polyMap c .w).at t⟩ := by
  fin_cases c <;> rfl

theorem mapDen_ne {K : Type*} [Field K] [CharZero K]
    (c : Fin 4) (m : Mode) (t : K) (ht : t ≠ 0) :
    eval t (polyMap c m).den ≠ 0 := by
  fin_cases c <;> cases m <;>
    simp [polyMap,Surface1.uMap,Surface1.vMap,Surface1.wMap,
      Surface2.uMap,Surface2.vMap,Surface2.wMap,
      Surface3.uMap,Surface3.vMap,Surface3.wMap,
      Surface4.uMap,Surface4.vMap,Surface4.wMap,eval,ht]

def divideUnit {R : Type*} [CommRing R] (a b : R) (hb : IsUnit b) : R :=
  a * (↑hb.unit⁻¹ : R)

theorem divideUnit_mul {R : Type*} [CommRing R] (a b : R) (hb : IsUnit b) :
    divideUnit a b hb * b = a := by
  unfold divideUnit
  rw [mul_assoc,← hb.unit_spec,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]

theorem divideUnit_unique {R : Type*} [CommRing R] (a b x : R) (hb : IsUnit b)
    (h : x*b=a) : x = divideUnit a b hb := by
  calc
    x = x * (b * (↑hb.unit⁻¹ : R)) := by
      rw [← hb.unit_spec,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    _ = divideUnit a b hb := by rw [← mul_assoc,h]; rfl

theorem divideUnit_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : R) (hb : IsUnit b) (hc : IsUnit (f b)) :
    f (divideUnit a b hb) = divideUnit (f a) (f b) hc := by
  apply divideUnit_unique
  rw [← map_mul,divideUnit_mul]

theorem divideUnit_field {K : Type*} [Field K] (a b : K) (hb : IsUnit b) :
    divideUnit a b hb = a / b := by
  symm
  apply divideUnit_unique
  exact div_mul_cancel₀ _ hb.ne_zero

def fraction {R : Type*} [CommRing R] (t : R) (N D : Coeffs)
    (hd : IsUnit (eval t D)) : R := divideUnit (eval t N) (eval t D) hd

theorem fraction_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (N D : Coeffs)
    (hd : IsUnit (eval t D)) (he : IsUnit (eval (f t) D)) :
    f (fraction t N D hd) = fraction (f t) N D he := by
  unfold fraction
  have h := divideUnit_map f (eval t N) (eval t D) hd (hd.map f)
  simpa only [eval_hom] using h

theorem fraction_field {K : Type*} [Field K] (t : K) (N D : Coeffs)
    (hd : IsUnit (eval t D)) :
    fraction t N D hd = eval t N / eval t D :=
  divideUnit_field _ _ _

structure Denominators {R : Type*} [CommRing R] (c : Fin 4) (t h : R) : Prop where
  base : IsUnit (eval t Lwh.family.den)
  chart : IsUnit (eval h (chartData c).den)
  transport : ∀ m, IsUnit (eval t (polyMap c m).den)
  weight : ∀ s : Terms, IsUnit (eval t (RestrictedDimensions.weight c s).den)
  invWeight : ∀ s : Terms, IsUnit (eval t (RestrictedDimensions.weight c s).inv.den)

theorem Denominators.map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {c : Fin 4} {t h : R} (d : Denominators c t h) :
    Denominators c (f t) (f h) := by
  constructor
  · simpa only [eval_hom] using d.base.map f
  · simpa only [eval_hom] using d.chart.map f
  · intro m; simpa only [eval_hom] using (d.transport m).map f
  · intro s; simpa only [eval_hom] using (d.weight s).map f
  · intro s; simpa only [eval_hom] using (d.invWeight s).map f

def familyPoint {R : Type*} [CommRing R] (f : Family) (t : R)
    (hd : IsUnit (eval t f.den)) : Dec R :=
  ⟨fun s a => fraction t (f.u a s) f.den hd,
   fun s a => fraction t (f.v a s) f.den hd,
   fun s a => fraction t (f.w a s) f.den hd⟩

theorem familyPoint_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (D : Family) (t : R)
    (hd : IsUnit (eval t D.den)) (he : IsUnit (eval (f t) D.den)) :
    (familyPoint D t hd).map f = familyPoint D (f t) he := by
  apply point_eq <;> intro s a <;> exact fraction_map f t _ _ hd he

theorem familyPoint_field {K : Type*} [Field K] (D : Family) (t : K)
    (hd : IsUnit (eval t D.den)) : familyPoint D t hd = point D t := by
  apply point_eq <;> intro s a <;> exact fraction_field t _ _ hd

def unitMaps {R : Type*} [CommRing R] (c : Fin 4) (t : R)
    (hd : ∀ m, IsUnit (eval t (polyMap c m).den)) : LinearMaps R :=
  ⟨fun a b => fraction t ((polyMap c .u).coeff a b) (polyMap c .u).den (hd .u),
   fun a b => fraction t ((polyMap c .v).coeff a b) (polyMap c .v).den (hd .v),
   fun a b => fraction t ((polyMap c .w).coeff a b) (polyMap c .w).den (hd .w)⟩

theorem unitMaps_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Fin 4) (t : R)
    (hd : ∀ m, IsUnit (eval t (polyMap c m).den))
    (he : ∀ m, IsUnit (eval (f t) (polyMap c m).den)) :
    mapLinear f (unitMaps c t hd) = unitMaps c (f t) he := by
  unfold mapLinear unitMaps
  congr 1 <;> funext a b <;> exact fraction_map f t _ _ _ _

theorem unitMaps_field {K : Type*} [Field K] (c : Fin 4) (t : K)
    (hd : ∀ m, IsUnit (eval t (polyMap c m).den)) :
    unitMaps c t hd = transportAt c t := by
  rw [polyMap_binding]
  unfold unitMaps
  congr 1 <;> funext a b <;> exact fraction_field t _ _ _

def weightValue {R : Type*} [CommRing R] (w : Weight) (t : R)
    (hd : IsUnit (eval t w.den)) : R := fraction t w.num w.den hd

def actualSurface {R : Type*} [CommRing R] (c : Fin 4) (t h : R)
    (d : Denominators c t h) : Dec R :=
  patch (support c) (familyPoint Lwh.family t d.base)
    (scalePair
      (fun s => weightValue (RestrictedDimensions.weight c s) t (d.weight s))
      (fun s => weightValue (RestrictedDimensions.weight c s).inv t (d.invWeight s))
      (applyMaps (unitMaps c t d.transport) (familyPoint (chartData c) h d.chart)))

theorem map_patch {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T : Finset Terms) (P Q : Dec R) :
    (patch T P Q).map f = patch T (P.map f) (Q.map f) := by
  apply point_eq <;> intro s a <;> by_cases hs : s ∈ T <;>
    simp [patch,Decomposition.map,hs]

theorem actualSurface_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Fin 4) (t h : R)
    (d : Denominators c t h) (e : Denominators c (f t) (f h)) :
    (actualSurface c t h d).map f = actualSurface c (f t) (f h) e := by
  unfold actualSurface
  rw [map_patch,familyPoint_map f _ _ _ e.base,map_scalePair,map_applyMaps,
    unitMaps_map f _ _ _ e.transport,familyPoint_map f _ _ _ e.chart]
  congr 2 <;> funext s <;> exact fraction_map f t _ _ _ _

theorem actualSurface_field {K : Type*} [Field K] [CharZero K]
    (c : Fin 4) (t h : K) (d : Denominators c t h) :
    actualSurface c t h d = surface c t h := by
  rw [surface_formula]
  unfold actualSurface rawSurface
  rw [familyPoint_field,unitMaps_field,familyPoint_field]
  congr 2 <;> funext s <;> exact fraction_field t _ _ _

theorem fieldDenominators {K : Type*} [Field K] [CharZero K]
    (c : Fin 4) (t h : K) (ht : t ≠ 0)
    (hh : eval h (chartData c).den ≠ 0) : Denominators c t h := by
  constructor
  · apply isUnit_iff_ne_zero.mpr
    simp [Lwh.family,eval,ht]
  · exact isUnit_iff_ne_zero.mpr hh
  · intro m
    exact isUnit_iff_ne_zero.mpr (mapDen_ne c m t ht)
  · intro s
    exact isUnit_iff_ne_zero.mpr ((RestrictedDimensions.weight c s).den_ne t ht)
  · intro s
    exact isUnit_iff_ne_zero.mpr ((RestrictedDimensions.weight c s).inv.den_ne t ht)

end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.actualSurface_map
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.actualSurface_field
