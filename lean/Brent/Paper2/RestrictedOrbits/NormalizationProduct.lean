import Brent.Paper2.RestrictedOrbits.SliceIsolation

/-! Normalization is an exact product decomposition of the pivot-open
functor, including on nonreduced coefficient rings. The proof uses
only invertible pivots, not division by arbitrary elements. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent
noncomputable section
variable {K : Type*} [Field K] {q : Table K} {S : Finset Term}
variable (p : Pivots q S)
variable {R B : Type*} [CommRing R] [CommRing B]

def mapScale (f : R →+* B) (g : Scale S R) : Scale S B :=
  (fun s => Units.map f.toMonoidHom (g.1 s),
   fun s => Units.map f.toMonoidHom (g.2 s))

theorem map_extend (f : R →+* B) (l : S → Rˣ) (s : Term) :
    Units.map f.toMonoidHom (extend S l s) =
      extend S (fun t => Units.map f.toMonoidHom (l t)) s := by
  by_cases hs : s ∈ S <;> simp [extend,hs]

theorem map_act (f : R →+* B) (g : Scale S R) (d : Table R) :
    (act S g d).map f = act S (mapScale f g) (d.map f) := by
  simp only [act,Decomposition.map_rescale,map_extend,mapScale]

theorem fixes_map (f : K →+* R) (g : R →+* B) (F : Set Var)
    (d : Table R) (hd : Fixes f q F d) :
    Fixes (g.comp f) q F (d.map g) := by
  intro x hx
  rw [coordinates_map,hd x hx]
  rfl

theorem unitPivots_map (f : R →+* B) (d : Table R) (hd : UnitPivots p d) :
    UnitPivots p (d.map f) :=
  fun s => ⟨(hd s).1.map f,(hd s).2.map f⟩

theorem normalized_u (f : K →+* R) (d : Table R)
    (hd : Fixes f q (sliceFixed p) d) (s : S) :
    d.u s.val (p.u s) = f (q.u s.val (p.u s)) :=
  hd (s.val,.u,p.u s) (Or.inr (Or.inl ⟨s,rfl⟩))

theorem normalized_v (f : K →+* R) (d : Table R)
    (hd : Fixes f q (sliceFixed p) d) (s : S) :
    d.v s.val (p.v s) = f (q.v s.val (p.v s)) :=
  hd (s.val,.v,p.v s) (Or.inr (Or.inr ⟨s,rfl⟩))

theorem normalized_unitPivots (f : K →+* R) (d : Table R)
    (hd : Fixes f q (sliceFixed p) d) : UnitPivots p d := by
  intro s
  rw [normalized_u p f d hd s,normalized_v p f d hd s]
  exact ⟨(baseU p f s).isUnit,(baseV p f s).isUnit⟩

theorem act_unitPivots (g : Scale S R) (d : Table R) (hd : UnitPivots p d) :
    UnitPivots p (act S g d) := by
  intro s
  rw [act_u,act_v]
  exact ⟨(g.1 s).isUnit.mul (hd s).1,(g.2 s).isUnit.mul (hd s).2⟩

/-- Recover the original units, not just their action on the table. -/
theorem recover_of_normalized (f : K →+* R) (g : Scale S R) (d : Table R)
    (hd : Fixes f q (sliceFixed p) d)
    (hp : UnitPivots p (act S g d)) :
    recover p f (act S g d) hp = g := by
  apply Prod.ext
  · funext s
    have e := recover_u p f (act S g d) hp s
    rw [act_u,normalized_u p f d hd s] at e
    have he : (recover p f (act S g d) hp).1 s * baseU p f s =
        g.1 s * baseU p f s := Units.ext e
    exact mul_right_cancel he
  · funext s
    have e := recover_v p f (act S g d) hp s
    rw [act_v,normalized_v p f d hd s] at e
    have he : (recover p f (act S g d) hp).2 s * baseV p f s =
        g.2 s * baseV p f s := Units.ext e
    exact mul_right_cancel he

theorem normalize_of_normalized (f : K →+* R) (g : Scale S R) (d : Table R)
    (hd : Fixes f q (sliceFixed p) d) (hp : UnitPivots p (act S g d)) :
    normalize p f (act S g d) hp = d := by
  unfold normalize
  rw [recover_of_normalized p f g d hd hp,act_inverse]

theorem normalize_congr {f g : K →+* R} (hf : f = g)
    {d e : Table R} (he : d = e) (hd : UnitPivots p d) (hp : UnitPivots p e) :
    normalize p f d hd = normalize p g e hp := by
  subst g
  subst e
  rfl

theorem recover_congr {f g : K →+* R} (hf : f = g)
    {d e : Table R} (he : d = e) (hd : UnitPivots p d) (hp : UnitPivots p e) :
    recover p f d hd = recover p g e hp := by
  subst g
  subst e
  rfl

/-- Naturality of the normalized table with respect to every ring map. -/
theorem normalize_map (f : K →+* R) (h : R →+* B) (d : Table R)
    (hf : Fixes f q (external S) d) (hp : UnitPivots p d) :
    (normalize p f d hp).map h =
      normalize p (h.comp f) (d.map h) (unitPivots_map p h d hp) := by
  let n := normalize p f d hp
  let g := recover p f d hp
  have hn : Fixes (h.comp f) q (sliceFixed p) (n.map h) :=
    fixes_map f h _ n (normalize_fixes p f d hp hf)
  have he : act S (mapScale h g) (n.map h) = d.map h := by
    rw [← map_act]
    exact congrArg (Decomposition.map h) (restore p f d hp)
  let hu := act_unitPivots p (mapScale h g) (n.map h)
    (normalized_unitPivots p (h.comp f) (n.map h) hn)
  have he' := normalize_of_normalized p (h.comp f) (mapScale h g) (n.map h) hn hu
  exact he'.symm.trans (normalize_congr p rfl he hu (unitPivots_map p h d hp))

theorem recover_map (f : K →+* R) (h : R →+* B) (d : Table R)
    (hf : Fixes f q (external S) d) (hp : UnitPivots p d) :
    mapScale h (recover p f d hp) =
      recover p (h.comp f) (d.map h) (unitPivots_map p h d hp) := by
  let n := normalize p f d hp
  let g := recover p f d hp
  have hn : Fixes (h.comp f) q (sliceFixed p) (n.map h) :=
    fixes_map f h _ n (normalize_fixes p f d hp hf)
  have he : act S (mapScale h g) (n.map h) = d.map h := by
    rw [← map_act]
    exact congrArg (Decomposition.map h) (restore p f d hp)
  let hu := act_unitPivots p (mapScale h g) (n.map h)
    (normalized_unitPivots p (h.comp f) (n.map h) hn)
  have he' := recover_of_normalized p (h.comp f) (mapScale h g) (n.map h) hn hu
  exact he'.symm.trans (recover_congr p rfl he hu (unitPivots_map p h d hp))

abbrev PivotPoints (f : K →+* R) :=
  {d : Table R // d.Solves ∧ Fixes f q (external S) d ∧ UnitPivots p d}

abbrev SlicePoints (f : K →+* R) :=
  {d : Table R // d.Solves ∧ Fixes f q (sliceFixed p) d}

def productForward (f : K →+* R) (d : PivotPoints p f) :
    Scale S R × SlicePoints p f :=
  (recover p f d.val d.property.2.2,
   ⟨normalize p f d.val d.property.2.2,
    normalize_solves p f d.val d.property.2.2 d.property.1,
    normalize_fixes p f d.val d.property.2.2 d.property.2.1⟩)

def productBackward (f : K →+* R) (z : Scale S R × SlicePoints p f) :
    PivotPoints p f :=
  ⟨act S z.1 z.2.val,
    act_solves S z.1 z.2.property.1,
    act_fixes_external S z.1 f q z.2.val
      (fun x hx => z.2.property.2 x (Or.inl hx)),
    act_unitPivots p z.1 z.2.val
      (normalized_unitPivots p f z.2.val z.2.property.2)⟩

/-- Exact inverse transformations on all coefficient-ring-valued
points of the represented functors. -/
def normalizationProduct (f : K →+* R) :
    PivotPoints p f ≃ Scale S R × SlicePoints p f where
  toFun := productForward p f
  invFun := productBackward p f
  left_inv d := by
    apply Subtype.ext
    exact restore p f d.val d.property.2.2
  right_inv z := by
    apply Prod.ext
    · exact recover_of_normalized p f z.1 z.2.val z.2.property.2 _
    · apply Subtype.ext
      exact normalize_of_normalized p f z.1 z.2.val z.2.property.2 _

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.recover_of_normalized
#print axioms Brent.Paper2.RestrictedOrbits.normalize_map
#print axioms Brent.Paper2.RestrictedOrbits.normalizationProduct
