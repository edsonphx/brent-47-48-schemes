import Brent.Paper2.RestrictedOrbits.RestrictedScheme
import Brent.BinaryScheme.ConnectedSymmetry

/-! The actual restricted product-one scaling action. All definitions
and inverse statements are valid over arbitrary commutative rings.
The pivots are chosen in the first two modes of each active summand;
the third factor is scaled by the inverse product. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent
noncomputable section

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]

abbrev Scale (S : Finset Term) (R : Type*) [CommRing R] :=
  (S → Rˣ) × (S → Rˣ)

def extend (S : Finset Term) (l : S → Rˣ) (s : Term) : Rˣ :=
  if h : s ∈ S then l ⟨s,h⟩ else 1

@[simp] theorem extend_mem (S : Finset Term) (l : S → Rˣ) (s : S) :
    extend S l s.val = l s := by
  simp [extend,s.property]

@[simp] theorem extend_not_mem (S : Finset Term) (l : S → Rˣ)
    (s : Term) (h : s ∉ S) : extend S l s = 1 := by
  simp [extend,h]

def act (S : Finset Term) (g : Scale S R) (d : Table R) : Table R :=
  d.rescale (extend S g.1) (extend S g.2)

def inverse (S : Finset Term) (g : Scale S R) : Scale S R :=
  (fun s => (g.1 s)⁻¹,fun s => (g.2 s)⁻¹)

theorem extend_inverse (S : Finset Term) (l : S → Rˣ) (s : Term) :
    extend S (fun t => (l t)⁻¹) s = (extend S l s)⁻¹ := by
  by_cases h : s ∈ S <;> simp [extend,h]

theorem act_inverse (S : Finset Term) (g : Scale S R) (d : Table R) :
    act S (inverse S g) (act S g d) = d := by
  have hl : extend S (fun t => (g.1 t)⁻¹) =
      fun s => (extend S g.1 s)⁻¹ := funext (extend_inverse S g.1)
  have hm : extend S (fun t => (g.2 t)⁻¹) =
      fun s => (extend S g.2 s)⁻¹ := funext (extend_inverse S g.2)
  unfold act inverse
  rw [hl,hm]
  exact Brent.BinaryScheme.undo_rescale _ _ _

theorem inverse_inverse (S : Finset Term) (g : Scale S R) :
    inverse S (inverse S g) = g := by
  rcases g with ⟨l,m⟩
  simp [inverse]

theorem inverse_act (S : Finset Term) (g : Scale S R) (d : Table R) :
    act S g (act S (inverse S g) d) = d := by
  simpa only [inverse_inverse] using act_inverse S (inverse S g) d

theorem act_solves (S : Finset Term) (g : Scale S R) {d : Table R}
    (hd : d.Solves) : (act S g d).Solves :=
  Decomposition.solves_rescale hd _ _

theorem act_external (S : Finset Term) (g : Scale S R) (d : Table R)
    (x : Var) (hx : x ∈ external S) :
    (act S g d).coordinates x = d.coordinates x := by
  rcases x with ⟨s,m,a⟩
  have hs : s ∉ S := hx
  cases m <;> simp [act,Decomposition.rescale,Decomposition.coordinates,
    extend_not_mem S _ s hs]

theorem act_fixes_external (S : Finset Term) (g : Scale S R) (f : K →+* R)
    (q : Table K) (d : Table R) (hd : Fixes f q (external S) d) :
    Fixes f q (external S) (act S g d) := by
  intro x hx
  rw [act_external S g d x hx,hd x hx]

theorem act_u (S : Finset Term) (g : Scale S R) (d : Table R)
    (s : S) (a : Entry) :
    (act S g d).u s.val a = (g.1 s : R) * d.u s.val a := by
  simp [act,Decomposition.rescale]

theorem act_v (S : Finset Term) (g : Scale S R) (d : Table R)
    (s : S) (a : Entry) :
    (act S g d).v s.val a = (g.2 s : R) * d.v s.val a := by
  simp [act,Decomposition.rescale]

/-- Nonzero pivots of the actual marked factors. -/
structure Pivots (q : Table K) (S : Finset Term) where
  u : S → Entry
  v : S → Entry
  u_ne : ∀ s, q.u s.val (u s) ≠ 0
  v_ne : ∀ s, q.v s.val (v s) ≠ 0

variable {q : Table K} {S : Finset Term} (p : Pivots q S)

def pivotSet : Set Var :=
  Set.range (fun s : S => (s.val,.u,p.u s)) ∪
  Set.range (fun s : S => (s.val,.v,p.v s))

def sliceFixed : Set Var := external S ∪ pivotSet p

def UnitPivots (d : Table R) : Prop :=
  ∀ s : S, IsUnit (d.u s.val (p.u s)) ∧ IsUnit (d.v s.val (p.v s))

def baseU (f : K →+* R) (s : S) : Rˣ :=
  Units.map f.toMonoidHom (Units.mk0 _ (p.u_ne s))

def baseV (f : K →+* R) (s : S) : Rˣ :=
  Units.map f.toMonoidHom (Units.mk0 _ (p.v_ne s))

@[simp] theorem baseU_val (f : K →+* R) (s : S) :
    (baseU p f s : R) = f (q.u s.val (p.u s)) := rfl

@[simp] theorem baseV_val (f : K →+* R) (s : S) :
    (baseV p f s : R) = f (q.v s.val (p.v s)) := rfl

/-- The recovered units are regular ratios, not formal parameters. -/
def recover (f : K →+* R) (d : Table R) (hd : UnitPivots p d) : Scale S R :=
  (fun s => (hd s).1.unit * (baseU p f s)⁻¹,
   fun s => (hd s).2.unit * (baseV p f s)⁻¹)

theorem recover_u (f : K →+* R) (d : Table R) (hd : UnitPivots p d) (s : S) :
    ((recover p f d hd).1 s : R) * f (q.u s.val (p.u s)) =
      d.u s.val (p.u s) := by
  rw [← baseU_val p f s]
  change (((hd s).1.unit * (baseU p f s)⁻¹ : Rˣ) : R) *
    (baseU p f s : R) = _
  rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact (hd s).1.unit_spec

theorem recover_v (f : K →+* R) (d : Table R) (hd : UnitPivots p d) (s : S) :
    ((recover p f d hd).2 s : R) * f (q.v s.val (p.v s)) =
      d.v s.val (p.v s) := by
  rw [← baseV_val p f s]
  change (((hd s).2.unit * (baseV p f s)⁻¹ : Rˣ) : R) *
    (baseV p f s : R) = _
  rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact (hd s).2.unit_spec

def normalize (f : K →+* R) (d : Table R) (hd : UnitPivots p d) : Table R :=
  act S (inverse S (recover p f d hd)) d

theorem normalize_u (f : K →+* R) (d : Table R) (hd : UnitPivots p d) (s : S) :
    (normalize p f d hd).u s.val (p.u s) = f (q.u s.val (p.u s)) := by
  rw [normalize,act_u,inverse]
  rw [← recover_u p f d hd s,← mul_assoc,← Units.val_mul,inv_mul_cancel]
  simp

theorem normalize_v (f : K →+* R) (d : Table R) (hd : UnitPivots p d) (s : S) :
    (normalize p f d hd).v s.val (p.v s) = f (q.v s.val (p.v s)) := by
  rw [normalize,act_v,inverse]
  rw [← recover_v p f d hd s,← mul_assoc,← Units.val_mul,inv_mul_cancel]
  simp

theorem normalize_solves (f : K →+* R) (d : Table R)
    (hd : UnitPivots p d) (hs : d.Solves) : (normalize p f d hd).Solves :=
  act_solves S _ hs

theorem normalize_fixes (f : K →+* R) (d : Table R)
    (hd : UnitPivots p d) (hf : Fixes f q (external S) d) :
    Fixes f q (sliceFixed p) (normalize p f d hd) := by
  intro x hx
  rcases hx with he | hp
  · exact act_fixes_external S _ f q d hf x he
  · rcases hp with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · exact normalize_u p f d hd s
    · exact normalize_v p f d hd s

theorem restore (f : K →+* R) (d : Table R) (hd : UnitPivots p d) :
    act S (recover p f d hd) (normalize p f d hd) = d :=
  inverse_act S _ _

/-- Trivial stabilizer, over arbitrary coefficient rings, not only fields.
A unit pivot permits cancellation of each individual scaling parameter. -/
theorem act_injective_of_pivots (d : Table R) (hd : UnitPivots p d)
    {g h : Scale S R} (he : act S g d = act S h d) : g = h := by
  apply Prod.ext
  · funext s
    have e := congrArg (fun D : Table R => D.u s.val (p.u s)) he
    rw [act_u,act_u] at e
    obtain ⟨u,hu⟩ := (hd s).1
    rw [← hu] at e
    have e' : g.1 s * u = h.1 s * u := Units.ext e
    exact mul_right_cancel e'
  · funext s
    have e := congrArg (fun D : Table R => D.v s.val (p.v s)) he
    rw [act_v,act_v] at e
    obtain ⟨u,hu⟩ := (hd s).2
    rw [← hu] at e
    have e' : g.2 s * u = h.2 s * u := Units.ext e
    exact mul_right_cancel e'

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.act_external
#print axioms Brent.Paper2.RestrictedOrbits.act_solves
#print axioms Brent.Paper2.RestrictedOrbits.normalize_fixes
#print axioms Brent.Paper2.RestrictedOrbits.restore
#print axioms Brent.Paper2.RestrictedOrbits.act_injective_of_pivots
