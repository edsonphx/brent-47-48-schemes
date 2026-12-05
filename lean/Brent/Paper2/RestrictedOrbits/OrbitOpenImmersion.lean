import Brent.Paper2.RestrictedOrbits.TorusRing

/-! Scheme-theoretic restricted orbit openness from the actual normalized
cotangent condition. The two principal localizations are isomorphic
to the finite-type torus itself, compatibly with the original coordinate
map. This is an open immersion of affine schemes, not merely a statement
about K-points. The concrete rank-552 input is a separate obligation. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent MvPolynomial
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] {q : Table K} {S : Finset Term}
variable (p : Pivots q S) (hq : q.Solves)

section Auxiliary
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

theorem table_map_comp (f : A →+* B) (g : B →+* R) (d : Table A) :
    (d.map f).map g = d.map (g.comp f) := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a <;> rfl

theorem unit_finset_prod {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem base_fixes (f : K →+* R) (F : Set Var) : Fixes f q F (q.map f) :=
  fun x _ => coordinates_map f q x

end Auxiliary

section OrbitMorphism

include p in
def torusTable : Table (TorusRing K S) :=
  act S (torusScale K S) (q.map (torusConstants K S))

theorem torusTable_solves : (torusTable p).Solves :=
  act_solves S _ (Decomposition.solves_map _ hq)

theorem torusTable_fixes : Fixes (torusConstants K S) q (external S) (torusTable p) :=
  act_fixes_external S _ _ q _ (base_fixes _ _)

theorem torusTable_unitPivots : UnitPivots p (torusTable p) :=
  act_unitPivots p _ _ (base_has_unit_pivots p _)

/-- The original restricted orbit morphism, in the opposite direction
on coordinate rings. -/
def orbitHom : Ambient (q:=q) (S:=S) →+* TorusRing K S :=
  evaluate (torusConstants K S) q (external S) (torusTable p)
    (torusTable_solves p hq) (torusTable_fixes p)

theorem orbitHom_pivot_unit : IsUnit (orbitHom p hq (pivotProduct p)) := by
  rw [pivotProduct,map_prod]
  apply unit_finset_prod
  intro s _
  rw [map_mul]
  change IsUnit (orbitHom p hq (Ideal.Quotient.mk _ (X (s.val,.u,p.u s))) *
    orbitHom p hq (Ideal.Quotient.mk _ (X (s.val,.v,p.v s))))
  change IsUnit ((torusTable p).u s.val (p.u s) * (torusTable p).v s.val (p.v s))
  exact (torusTable_unitPivots p s).1.mul (torusTable_unitPivots p s).2

def orbitPivotHom : PivotRing p →+* TorusRing K S :=
  awayLift (orbitHom p hq) (pivotProduct p) (orbitHom_pivot_unit p hq)

@[simp] theorem orbitPivotHom_base (a : Ambient (q:=q) (S:=S)) :
    orbitPivotHom p hq (pivotBase p a) = orbitHom p hq a :=
  awayLift_base _ _ _ _

theorem orbitPivotHom_constants :
    (orbitPivotHom p hq).comp (pivotConstants p) = torusConstants K S := by
  apply RingHom.ext
  intro c
  change orbitPivotHom p hq (pivotBase p (Ideal.Quotient.mk _ (C c))) = _
  rw [orbitPivotHom_base]
  exact evaluate_C _ _ _ _ _ _ c

theorem orbitPivotHom_table : (pivotTable p).map (orbitPivotHom p hq) = torusTable p := by
  rw [pivotTable,table_map_comp]
  have he : (orbitPivotHom p hq).comp (pivotBase p) = orbitHom p hq := by
    apply RingHom.ext
    exact orbitPivotHom_base p hq
  rw [he]
  exact universal_map_evaluate _ _ _ _ _ _

theorem orbitPivotHom_normalized :
    (normalizedTable p).map (orbitPivotHom p hq) = q.map (torusConstants K S) := by
  have h := normalize_map p (pivotConstants p) (orbitPivotHom p hq)
    (pivotTable p) (pivotTable_fixes p) (pivotTable_unitPivots p)
  change (normalizedTable p).map (orbitPivotHom p hq) = _ at h
  refine h.trans ((normalize_congr p (orbitPivotHom_constants p hq)
    (orbitPivotHom_table p hq) _ (torusTable_unitPivots p)).trans ?_)
  exact normalize_of_normalized p _ _ _ (base_fixes _ _) _

/-- The normalized coordinates are constant on the genuine orbit.
In particular every denominator nonvanishing at the mark becomes
a unit on the entire torus. -/
theorem orbitPivotHom_normalizeHom :
    (orbitPivotHom p hq).comp (normalizeHom p) =
      (torusConstants K S).comp (mark q (sliceFixed p) hq) := by
  apply hom_ext
  · intro c
    change orbitPivotHom p hq (pivotConstants p c) = torusConstants K S c
    exact DFunLike.congr_fun (orbitPivotHom_constants p hq) c
  · intro x
    change orbitPivotHom p hq ((normalizedTable p).coordinates x) =
      torusConstants K S (q.coordinates x)
    rw [← coordinates_map,orbitPivotHom_normalized p hq,coordinates_map]

variable (t : Slice p)
variable (ht : mark q (sliceFixed p) hq t ≠ 0)

theorem orbitPivotHom_t_unit : IsUnit (orbitPivotHom p hq (normalizeHom p t)) := by
  rw [show orbitPivotHom p hq (normalizeHom p t) =
    torusConstants K S (mark q (sliceFixed p) hq t)
    from DFunLike.congr_fun (orbitPivotHom_normalizeHom p hq) t]
  exact (isUnit_iff_ne_zero.mpr ht).map (torusConstants K S)

def orbitOpenHom : OrbitOpenRing p t →+* TorusRing K S :=
  awayLift (orbitPivotHom p hq) (normalizeHom p t) (orbitPivotHom_t_unit p hq t ht)

def openBase : PivotRing p →+* OrbitOpenRing p t := algebraMap _ _

@[simp] theorem orbitOpenHom_base (a : PivotRing p) :
    orbitOpenHom p hq t ht (openBase p t a) = orbitPivotHom p hq a :=
  awayLift_base _ _ _ _

/-- Compatibility with the original restricted orbit map. -/
theorem orbitOpenHom_original :
    ((orbitOpenHom p hq t ht).comp (openBase p t)).comp (pivotBase p) =
      orbitHom p hq := by
  apply RingHom.ext
  intro a
  change orbitOpenHom p hq t ht (openBase p t (pivotBase p a)) = _
  rw [orbitOpenHom_base,orbitPivotHom_base]

end OrbitMorphism

section Inverse
variable (t : Slice p)

def openConstants : K →+* OrbitOpenRing p t :=
  (openBase p t).comp (pivotConstants p)

def openTable : Table (OrbitOpenRing p t) :=
  (pivotTable p).map (openBase p t)

theorem openTable_fixes : Fixes (openConstants p t) q (external S) (openTable p t) :=
  fixes_map _ _ _ _ (pivotTable_fixes p)

theorem openTable_unitPivots : UnitPivots p (openTable p t) :=
  unitPivots_map p _ _ (pivotTable_unitPivots p)

def recoveredScale : Scale S (OrbitOpenRing p t) :=
  recover p (openConstants p t) (openTable p t) (openTable_unitPivots p t)

def recoverHom : TorusRing K S →+* OrbitOpenRing p t :=
  torusEvaluate K S (openConstants p t) (recoveredScale p t)

theorem recoverHom_constants :
    (recoverHom p t).comp (torusConstants K S) = openConstants p t := by
  apply RingHom.ext
  intro c
  exact torusEvaluate_constant _ _ _ _ c

theorem recoverHom_scale : mapScale (recoverHom p t) (torusScale K S) =
    recoveredScale p t :=
  torusEvaluate_scale _ _ _ _

variable (hann : ∀ a ∈ markedIdeal q (sliceFixed p) hq, t*a = 0)

theorem open_normalized_eq :
    (normalizedTable p).map (openBase p t) = q.map (openConstants p t) := by
  have he := isolated_eval_eq p hq t hann (openConstants p t)
    ((openBase p t).comp (normalizeHom p))
    (fun c => by
      change openBase p t (normalizeHom p (Ideal.Quotient.mk _ (C c))) = _
      rw [normalizeHom_C]; rfl)
    (away_unit (normalizeHom p t))
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  · exact DFunLike.congr_fun he (Ideal.Quotient.mk _ (X (s,.u,a)))
  · exact DFunLike.congr_fun he (Ideal.Quotient.mk _ (X (s,.v,a)))
  · exact DFunLike.congr_fun he (Ideal.Quotient.mk _ (X (s,.w,a)))

/-- The universal point of the actual open is obtained by its recovered
scaling from the original constant marked point, as an identity IN
the coordinate ring, including its possible nilpotents. -/
theorem openTable_is_orbit :
    openTable p t = act S (recoveredScale p t) (q.map (openConstants p t)) := by
  have he := normalize_map p (pivotConstants p) (openBase p t)
    (pivotTable p) (pivotTable_fixes p) (pivotTable_unitPivots p)
  change (normalizedTable p).map (openBase p t) =
    normalize p (openConstants p t) (openTable p t) (openTable_unitPivots p t) at he
  have hn := he.symm.trans (open_normalized_eq p hq t hann)
  have hr := restore p (openConstants p t) (openTable p t) (openTable_unitPivots p t)
  exact hr.symm.trans (congrArg (act S (recoveredScale p t)) hn)

theorem open_hom_ext {R : Type*} [CommRing R]
    (f g : OrbitOpenRing p t →+* R)
    (hc : ∀ c, f (openConstants p t c) = g (openConstants p t c))
    (hx : ∀ x, f ((openTable p t).coordinates x) =
      g ((openTable p t).coordinates x)) : f = g := by
  apply away_hom_ext
  have he : f.comp (openBase p t) = g.comp (openBase p t) := by
    apply away_hom_ext
    have hh : (f.comp (openBase p t)).comp (pivotBase p) =
        (g.comp (openBase p t)).comp (pivotBase p) := by
      apply hom_ext
      · exact hc
      · intro x
        rcases x with ⟨s,m,a⟩
        cases m <;> exact hx (s,_,a)
    intro a
    exact DFunLike.congr_fun hh a
  intro a
  exact DFunLike.congr_fun he a

variable (ht : mark q (sliceFixed p) hq t ≠ 0)

theorem orbitOpenHom_constants :
    (orbitOpenHom p hq t ht).comp (openConstants p t) = torusConstants K S := by
  apply RingHom.ext
  intro c
  change orbitOpenHom p hq t ht (openBase p t (pivotConstants p c)) = _
  rw [orbitOpenHom_base]
  exact DFunLike.congr_fun (orbitPivotHom_constants p hq) c

theorem orbitOpenHom_table :
    (openTable p t).map (orbitOpenHom p hq t ht) = torusTable p := by
  rw [openTable,table_map_comp]
  have he : (orbitOpenHom p hq t ht).comp (openBase p t) = orbitPivotHom p hq := by
    apply RingHom.ext
    exact orbitOpenHom_base p hq t ht
  rw [he,orbitPivotHom_table]

theorem recoverHom_orbitOpenHom :
    (recoverHom p t).comp (orbitOpenHom p hq t ht) = RingHom.id _ := by
  apply open_hom_ext p t
  · intro c
    change recoverHom p t (orbitOpenHom p hq t ht (openConstants p t c)) =
      openConstants p t c
    rw [show orbitOpenHom p hq t ht (openConstants p t c) = torusConstants K S c
      from DFunLike.congr_fun (orbitOpenHom_constants p hq t ht) c]
    exact DFunLike.congr_fun (recoverHom_constants p t) c
  · intro x
    have he : ((openTable p t).map (orbitOpenHom p hq t ht)).map (recoverHom p t) =
        openTable p t := by
      rw [orbitOpenHom_table,torusTable,map_act,recoverHom_scale,table_map_comp,
        recoverHom_constants]
      exact (openTable_is_orbit p hq t hann).symm
    have hh := congrArg (fun d : Table (OrbitOpenRing p t) => d.coordinates x) he
    rw [coordinates_map,coordinates_map] at hh
    exact hh

theorem orbitOpenHom_recoveredScale :
    mapScale (orbitOpenHom p hq t ht) (recoveredScale p t) = torusScale K S := by
  have h := recover_map p (openConstants p t) (orbitOpenHom p hq t ht)
    (openTable p t) (openTable_fixes p t) (openTable_unitPivots p t)
  change mapScale (orbitOpenHom p hq t ht) (recoveredScale p t) = _ at h
  refine h.trans ((recover_congr p (orbitOpenHom_constants p hq t ht)
    (orbitOpenHom_table p hq t ht) _ (torusTable_unitPivots p)).trans ?_)
  exact recover_of_normalized p _ _ _ (base_fixes _ _) _

theorem orbitOpenHom_recoverHom :
    (orbitOpenHom p hq t ht).comp (recoverHom p t) = RingHom.id _ := by
  apply torus_hom_ext
  · intro c
    change orbitOpenHom p hq t ht (recoverHom p t (torusConstants K S c)) =
      torusConstants K S c
    rw [show recoverHom p t (torusConstants K S c) = openConstants p t c
      from DFunLike.congr_fun (recoverHom_constants p t) c]
    exact DFunLike.congr_fun (orbitOpenHom_constants p hq t ht) c
  · rintro ⟨s,i⟩
    fin_cases i
    · have he := congrArg (fun g : Scale S (TorusRing K S) => (g.1 s : TorusRing K S))
        (orbitOpenHom_recoveredScale p hq t ht)
      change orbitOpenHom p hq t ht ((recoveredScale p t).1 s : OrbitOpenRing p t) =
        (torusUnit K S (s,0) : TorusRing K S) at he
      rw [torusUnit_val] at he
      change orbitOpenHom p hq t ht (torusEvaluate K S (openConstants p t)
        (recoveredScale p t) (torusVariable K S (s,0))) = _
      rw [torusEvaluate_variable,scaleCoordinate_zero]
      exact he
    · have he := congrArg (fun g : Scale S (TorusRing K S) => (g.2 s : TorusRing K S))
        (orbitOpenHom_recoveredScale p hq t ht)
      change orbitOpenHom p hq t ht ((recoveredScale p t).2 s : OrbitOpenRing p t) =
        (torusUnit K S (s,1) : TorusRing K S) at he
      rw [torusUnit_val] at he
      change orbitOpenHom p hq t ht (torusEvaluate K S (openConstants p t)
        (recoveredScale p t) (torusVariable K S (s,1))) = _
      rw [torusEvaluate_variable,scaleCoordinate_one]
      exact he

/-- The actual open subscheme is isomorphic to the genuine scaling torus.
The isomorphism is explicitly the localization of the original orbit map. -/
def orbitOpenEquiv : OrbitOpenRing p t ≃+* TorusRing K S :=
  { orbitOpenHom p hq t ht with
    invFun := recoverHom p t
    left_inv := fun x => DFunLike.congr_fun (recoverHom_orbitOpenHom p hq t hann ht) x
    right_inv := fun x => DFunLike.congr_fun (orbitOpenHom_recoverHom p hq t ht) x }

end Inverse

/-- An affine open immersion criterion over the ORIGINAL coefficient
field. Its conclusion is a ring equivalence with the actual double
principal localization, compatible with the restricted orbit morphism.
Consequently the entire orbit (not just an open subset of its closure)
is an open subscheme containing the mark. -/
theorem scaling_orbit_open_immersion (h : SliceCotangentZero p hq) :
    ∃ (t : Slice p) (ht : mark q (sliceFixed p) hq t ≠ 0)
      (e : OrbitOpenRing p t ≃+* TorusRing K S),
      (e.toRingHom.comp (openBase p t)).comp (pivotBase p) = orbitHom p hq := by
  obtain ⟨t,ht,hann⟩ := exists_isolating_denominator p hq h
  refine ⟨t,ht,orbitOpenEquiv p hq t hann ht,?_⟩
  exact orbitOpenHom_original p hq t ht

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.orbitPivotHom_normalizeHom
#print axioms Brent.Paper2.RestrictedOrbits.openTable_is_orbit
#print axioms Brent.Paper2.RestrictedOrbits.orbitOpenEquiv
#print axioms Brent.Paper2.RestrictedOrbits.scaling_orbit_open_immersion
