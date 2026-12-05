import Brent.Paper2.RestrictedOrbits.NormalizationProduct
import Mathlib.RingTheory.Localization.Away.Basic

/-! Real coordinate rings of principal open subschemes and the regular
normalization morphism. Localizing at a product of pivots makes each
pivot a unit, without throwing away any nilpotent elements. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent MvPolynomial
open scoped BigOperators
noncomputable section

section Localization
variable {A R : Type*} [CommRing A] [CommRing R]

theorem powers_unit (f : A →+* R) (a : A) (h : IsUnit (f a))
    (s : Submonoid.powers a) : IsUnit (f s.val) := by
  obtain ⟨n,hn⟩ := s.property
  rw [← hn,map_pow]
  exact h.pow n

def awayLift (f : A →+* R) (a : A) (h : IsUnit (f a)) :
    Localization.Away a →+* R :=
  IsLocalization.lift (M := Submonoid.powers a) (g := f) (powers_unit f a h)

@[simp] theorem awayLift_base (f : A →+* R) (a : A) (h : IsUnit (f a))
    (b : A) : awayLift f a h (algebraMap A (Localization.Away a) b) = f b :=
  IsLocalization.lift_eq _ _

theorem away_unit (a : A) :
    IsUnit (algebraMap A (Localization.Away a) a) :=
  IsLocalization.map_units _ ⟨a,Submonoid.mem_powers _⟩

theorem away_hom_ext (a : A) (f g : Localization.Away a →+* R)
    (h : ∀ b : A, f (algebraMap A (Localization.Away a) b) =
      g (algebraMap A (Localization.Away a) b)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  apply RingHom.ext
  exact h

/-- A product is a unit only if each factor is a unit, even in rings
with zero divisors. -/
theorem unit_of_finset_prod {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : IsUnit (∏ i ∈ s, f i)) (i : ι) (hi : i ∈ s) : IsUnit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact isUnit_of_mul_isUnit_left h
    · exact ih (isUnit_of_mul_isUnit_right h) hi

end Localization

variable {K : Type*} [Field K] {q : Table K} {S : Finset Term}
variable (p : Pivots q S)

abbrev Ambient := RestrictedRing q (external S)

def pivotProduct : Ambient (q:=q) (S:=S) :=
  ∏ s : S, (universal q (external S)).u s.val (p.u s) *
    (universal q (external S)).v s.val (p.v s)

abbrev PivotRing := Localization.Away (pivotProduct p)

def pivotBase : Ambient (q:=q) (S:=S) →+* PivotRing p :=
  algebraMap _ _

def pivotConstants : K →+* PivotRing p :=
  (pivotBase p).comp ((Ideal.Quotient.mk (fixedIdeal q (external S))).comp C)

def pivotTable : Table (PivotRing p) :=
  (universal q (external S)).map (pivotBase p)

theorem pivotTable_solves : (pivotTable p).Solves :=
  Decomposition.solves_map _ (universal_solves q (external S))

theorem pivotTable_fixes : Fixes (pivotConstants p) q (external S) (pivotTable p) :=
  fixes_map _ _ _ _ (universal_fixes q (external S))

theorem pivotTable_unitPivots : UnitPivots p (pivotTable p) := by
  have h : IsUnit (∏ s : S, (pivotTable p).u s.val (p.u s) *
      (pivotTable p).v s.val (p.v s)) := by
    have hu := away_unit (pivotProduct p)
    simpa only [pivotProduct,map_prod,map_mul,pivotTable,Decomposition.map,pivotBase]
      using hu
  intro s
  have h' := unit_of_finset_prod Finset.univ
    (fun t : S => (pivotTable p).u t.val (p.u t) * (pivotTable p).v t.val (p.v t))
    h s (Finset.mem_univ s)
  exact ⟨isUnit_of_mul_isUnit_left h',isUnit_of_mul_isUnit_right h'⟩

def normalizedTable : Table (PivotRing p) :=
  normalize p (pivotConstants p) (pivotTable p) (pivotTable_unitPivots p)

def normalizeHom : Slice p →+* PivotRing p :=
  evaluate (pivotConstants p) q (sliceFixed p) (normalizedTable p)
    (normalize_solves p _ _ _ (pivotTable_solves p))
    (normalize_fixes p _ _ _ (pivotTable_fixes p))

theorem normalizedTable_is_universal :
    (universal q (sliceFixed p)).map (normalizeHom p) = normalizedTable p :=
  universal_map_evaluate _ _ _ _ _ _

@[simp] theorem normalizeHom_C (c : K) :
    normalizeHom p (Ideal.Quotient.mk _ (C c)) = pivotConstants p c :=
  evaluate_C _ _ _ _ _ _ c

variable (hq : q.Solves)

theorem pivotProduct_mark_ne : mark q (external S) hq (pivotProduct p) ≠ 0 := by
  rw [pivotProduct,map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro s _
  rw [map_mul]
  change mark q (external S) hq (Ideal.Quotient.mk _ (X (s.val,.u,p.u s))) *
    mark q (external S) hq (Ideal.Quotient.mk _ (X (s.val,.v,p.v s))) ≠ 0
  simp only [mark,evaluate_X,Decomposition.coordinates]
  exact mul_ne_zero (p.u_ne s) (p.v_ne s)

/-- The original marked point lies in the actual pivot-open subscheme. -/
def pivotMark : PivotRing p →+* K :=
  awayLift (mark q (external S) hq) (pivotProduct p)
    (isUnit_iff_ne_zero.mpr (pivotProduct_mark_ne p hq))

@[simp] theorem pivotMark_base (a : Ambient (q:=q) (S:=S)) :
    pivotMark p hq (pivotBase p a) = mark q (external S) hq a :=
  awayLift_base _ _ _ _

theorem pivotMark_constants :
    (pivotMark p hq).comp (pivotConstants p) = RingHom.id K := by
  apply RingHom.ext
  intro c
  change pivotMark p hq (pivotBase p (Ideal.Quotient.mk _ (C c))) = c
  rw [pivotMark_base]
  exact evaluate_C _ _ _ _ _ _ c

theorem pivotMark_table : (pivotTable p).map (pivotMark p hq) = q := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  · change pivotMark p hq (pivotBase p (Ideal.Quotient.mk _ (X (s,.u,a)))) = q.u s a
    rw [pivotMark_base]
    exact evaluate_X _ _ _ _ _ _ _
  · change pivotMark p hq (pivotBase p (Ideal.Quotient.mk _ (X (s,.v,a)))) = q.v s a
    rw [pivotMark_base]
    exact evaluate_X _ _ _ _ _ _ _
  · change pivotMark p hq (pivotBase p (Ideal.Quotient.mk _ (X (s,.w,a)))) = q.w s a
    rw [pivotMark_base]
    exact evaluate_X _ _ _ _ _ _ _

/-- Any normalized table maps to itself under normalization. -/
theorem normalize_already_fixed {R : Type*} [CommRing R]
    (f : K →+* R) (d : Table R) (hf : Fixes f q (sliceFixed p) d)
    (hp : UnitPivots p d) : normalize p f d hp = d := by
  let g : Scale S R := (fun _ => 1,fun _ => 1)
  have he : act S g d = d := by
    apply Brent.BinaryScheme.decomposition_ext <;> funext s a <;>
      by_cases hs : s ∈ S <;>
      simp [act,g,extend,hs,Decomposition.rescale]
  let hu := act_unitPivots p g d hp
  have h := normalize_of_normalized p f g d hf hu
  exact (normalize_congr p rfl he hu hp).symm.trans h

theorem normalizedTable_mark : (normalizedTable p).map (pivotMark p hq) = q := by
  have he := normalize_map p (pivotConstants p) (pivotMark p hq)
    (pivotTable p) (pivotTable_fixes p) (pivotTable_unitPivots p)
  change (normalizedTable p).map (pivotMark p hq) = _ at he
  let hu : UnitPivots p q := fun s =>
    ⟨isUnit_iff_ne_zero.mpr (p.u_ne s),isUnit_iff_ne_zero.mpr (p.v_ne s)⟩
  exact he.trans ((normalize_congr p (pivotMark_constants p hq)
    (pivotMark_table p hq) _ hu).trans
    (normalize_already_fixed p (RingHom.id K) q (fun _ _ => rfl) hu))

theorem normalizeHom_mark :
    (pivotMark p hq).comp (normalizeHom p) = mark q (sliceFixed p) hq := by
  apply hom_ext
  · intro c
    simp only [RingHom.comp_apply,normalizeHom_C]
    rw [show pivotMark p hq (pivotConstants p c) = c from
      DFunLike.congr_fun (pivotMark_constants p hq) c]
    exact (evaluate_C _ _ _ _ _ _ c).symm
  · intro x
    change pivotMark p hq ((normalizedTable p).coordinates x) = q.coordinates x
    rw [← coordinates_map]
    exact congrArg (fun d : Table K => d.coordinates x) (normalizedTable_mark p hq)

/-- A second principal open inside the pivot-open scheme. Both
localizations are actual affine opens; no reduced quotient is used. -/
abbrev OrbitOpenRing (t : Slice p) :=
  Localization.Away (normalizeHom p t)

def orbitOpenMark (t : Slice p) (ht : mark q (sliceFixed p) hq t ≠ 0) :
    OrbitOpenRing p t →+* K :=
  awayLift (pivotMark p hq) (normalizeHom p t) (isUnit_iff_ne_zero.mpr
    (by rw [show pivotMark p hq (normalizeHom p t) = mark q (sliceFixed p) hq t
      from DFunLike.congr_fun (normalizeHom_mark p hq) t]; exact ht))

theorem orbitOpenMark_base (t : Slice p)
    (ht : mark q (sliceFixed p) hq t ≠ 0) (a : Ambient (q:=q) (S:=S)) :
    orbitOpenMark p hq t ht
      (algebraMap (PivotRing p) (OrbitOpenRing p t) (pivotBase p a)) =
      mark q (external S) hq a := by
  rw [orbitOpenMark,awayLift_base,pivotMark_base]

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.pivotTable_unitPivots
#print axioms Brent.Paper2.RestrictedOrbits.normalizeHom_mark
#print axioms Brent.Paper2.RestrictedOrbits.orbitOpenMark_base
