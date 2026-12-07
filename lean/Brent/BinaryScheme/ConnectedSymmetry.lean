import Brent.BinaryScheme.Universal
import Brent.BinaryScheme.Symmetry
import Brent.BinaryScheme.SchemeSymmetry
import Mathlib.Tactic.NoncommRing

/-! Fixed connected-action elements give actual automorphisms of the
ordered equation scheme over arbitrary commutative coefficient rings.
The construction uses the universal point, so it retains nilpotents
and transports the actual local rings rather than only field-valued
points. No archive-specific formal coordinates are used. -/
namespace Brent.BinaryScheme
open MvPolynomial

section InverseAction
variable {R α ι : Type*} [CommRing R] [Fintype α] [DecidableEq α]

/-- The existing change-of-basis convention, with its exact inverse. -/
theorem undo_basis (d : Decomposition R α ι) (P Q T : (Matrix α α R)ˣ) :
    (d.changeBasis P Q T).changeBasis P⁻¹ Q⁻¹ T⁻¹ = d := by
  apply decomposition_ext <;> funext s a
  · change (P.inv.transpose*(P.val.transpose*((fun i j => d.u s (i,j)) : Matrix α α R)*
      Q.inv.transpose)*Q.val.transpose) a.1 a.2 = d.u s a
    rw [show P.inv.transpose*(P.val.transpose*((fun i j => d.u s (i,j)) : Matrix α α R)*
        Q.inv.transpose)*Q.val.transpose =
        (P.inv.transpose*P.val.transpose)*((fun i j => d.u s (i,j)) : Matrix α α R)*
          (Q.inv.transpose*Q.val.transpose) by noncomm_ring,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    simp
  · change (Q.inv.transpose*(Q.val.transpose*((fun i j => d.v s (i,j)) : Matrix α α R)*
      T.inv.transpose)*T.val.transpose) a.1 a.2 = d.v s a
    rw [show Q.inv.transpose*(Q.val.transpose*((fun i j => d.v s (i,j)) : Matrix α α R)*
        T.inv.transpose)*T.val.transpose =
        (Q.inv.transpose*Q.val.transpose)*((fun i j => d.v s (i,j)) : Matrix α α R)*
          (T.inv.transpose*T.val.transpose) by noncomm_ring,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    simp
  · change (P.val*(P.inv*((fun i j => d.w s (i,j)) : Matrix α α R)*T.val)*T.inv) a.1 a.2 = d.w s a
    rw [show P.val*(P.inv*((fun i j => d.w s (i,j)) : Matrix α α R)*T.val)*T.inv =
      (P.val*P.inv)*((fun i j => d.w s (i,j)) : Matrix α α R)*(T.val*T.inv) by noncomm_ring]
    simp

theorem undo_rescale (d : Decomposition R α ι) (a b : ι → Rˣ) :
    (d.rescale a b).rescale (fun s => (a s)⁻¹) (fun s => (b s)⁻¹) = d := by
  apply decomposition_ext <;> funext s x <;>
    simp [Decomposition.rescale, ← mul_assoc]
  all_goals
    calc
      _ = ((a s).val * ↑((a s)⁻¹)) * ((b s).val * ↑((b s)⁻¹)) * d.w s x := by ring
      _ = _ := by simp

end InverseAction

structure ConnectedAction (R α ι : Type*) [CommRing R] [Fintype α] [DecidableEq α] where
  P : (Matrix α α R)ˣ
  Q : (Matrix α α R)ˣ
  T : (Matrix α α R)ˣ
  l : ι → Rˣ
  m : ι → Rˣ

namespace ConnectedAction
variable {R α ι : Type*} [CommRing R] [Fintype α] [DecidableEq α] [Fintype ι]
variable (g : ConnectedAction R α ι)

section ChangeRing
variable {S : Type*} [CommRing S] (f : R →+* S)

def act (d : Decomposition S α ι) : Decomposition S α ι :=
  (d.changeBasis (Units.map f.mapMatrix.toMonoidHom g.P)
    (Units.map f.mapMatrix.toMonoidHom g.Q)
    (Units.map f.mapMatrix.toMonoidHom g.T)).rescale
    (fun s => Units.map f.toMonoidHom (g.l s))
    (fun s => Units.map f.toMonoidHom (g.m s))

def unact (d : Decomposition S α ι) : Decomposition S α ι :=
  (d.rescale (fun s => (Units.map f.toMonoidHom (g.l s))⁻¹)
    (fun s => (Units.map f.toMonoidHom (g.m s))⁻¹)).changeBasis
    (Units.map f.mapMatrix.toMonoidHom g.P)⁻¹
    (Units.map f.mapMatrix.toMonoidHom g.Q)⁻¹
    (Units.map f.mapMatrix.toMonoidHom g.T)⁻¹

theorem unact_act (d : Decomposition S α ι) :
    g.unact f (g.act f d) = d := by
  unfold unact act
  rw [undo_rescale, undo_basis]

theorem act_unact (d : Decomposition S α ι) :
    g.act f (g.unact f d) = d := by
  unfold act unact
  have h := undo_basis
    (d.rescale (fun s => (Units.map f.toMonoidHom (g.l s))⁻¹)
      (fun s => (Units.map f.toMonoidHom (g.m s))⁻¹))
    (Units.map f.mapMatrix.toMonoidHom g.P)⁻¹
    (Units.map f.mapMatrix.toMonoidHom g.Q)⁻¹
    (Units.map f.mapMatrix.toMonoidHom g.T)⁻¹
  simp only [inv_inv] at h
  rw [h]
  have h' := undo_rescale d (fun s => (Units.map f.toMonoidHom (g.l s))⁻¹)
    (fun s => (Units.map f.toMonoidHom (g.m s))⁻¹)
  simp only [inv_inv] at h'
  exact h'

theorem act_solves {d : Decomposition S α ι} (hd : d.Solves) :
    (g.act f d).Solves :=
  Decomposition.solves_rescale
    (Decomposition.solves_changeBasis hd _ _ _) _ _

theorem unact_solves {d : Decomposition S α ι} (hd : d.Solves) :
    (g.unact f d).Solves :=
  Decomposition.solves_changeBasis (Decomposition.solves_rescale hd _ _) _ _ _

theorem map_act {B : Type*} [CommRing B] (h : S →+* B) (d : Decomposition S α ι) :
    (g.act f d).map h = g.act (h.comp f) (d.map h) := by
  have hm (U : (Matrix α α R)ˣ) :
      Units.map h.mapMatrix.toMonoidHom (Units.map f.mapMatrix.toMonoidHom U) =
        Units.map (h.comp f).mapMatrix.toMonoidHom U := by
    apply Units.ext
    rfl
  have hs (u : Rˣ) :
      Units.map h.toMonoidHom (Units.map f.toMonoidHom u) =
        Units.map (h.comp f).toMonoidHom u := by
    apply Units.ext
    rfl
  simp only [act, Decomposition.map_rescale, Decomposition.map_changeBasis, hm, hs]

theorem map_unact {B : Type*} [CommRing B] (h : S →+* B) (d : Decomposition S α ι) :
    (g.unact f d).map h = g.unact (h.comp f) (d.map h) := by
  apply (Function.LeftInverse.injective (g.unact_act (h.comp f)))
  rw [← g.map_act f h, g.act_unact, g.act_unact]

end ChangeRing

private noncomputable def constants : R →+* CoordinateRing R α ι :=
  (Ideal.Quotient.mk (brentIdeal R α ι)).comp C

noncomputable def forward : CoordinateRing R α ι →+* CoordinateRing R α ι :=
  evaluate constants (g.act constants universal) (g.act_solves constants universal_solves)

noncomputable def backward : CoordinateRing R α ι →+* CoordinateRing R α ι :=
  evaluate constants (g.unact constants universal) (g.unact_solves constants universal_solves)

private theorem forward_constants : g.forward.comp constants = constants := by
  apply RingHom.ext
  intro a
  change evaluate constants (g.act constants universal)
    (g.act_solves constants universal_solves) (Ideal.Quotient.mk _ (C a)) = constants a
  exact evaluate_C constants (g.act constants universal)
    (g.act_solves constants universal_solves) a

private theorem backward_constants : g.backward.comp constants = constants := by
  apply RingHom.ext
  intro a
  change evaluate constants (g.unact constants universal)
    (g.unact_solves constants universal_solves) (Ideal.Quotient.mk _ (C a)) = constants a
  exact evaluate_C constants (g.unact constants universal)
    (g.unact_solves constants universal_solves) a

private theorem forward_universal :
    (universal (R:=R) (α:=α) (ι:=ι)).map g.forward =
      g.act constants universal :=
  universal_map_evaluate _ _ _

private theorem backward_universal :
    (universal (R:=R) (α:=α) (ι:=ι)).map g.backward =
      g.unact constants universal :=
  universal_map_evaluate _ _ _

private theorem comp_forward_backward :
    g.forward.comp g.backward = RingHom.id (CoordinateRing R α ι) := by
  apply Brent.BinaryScheme.hom_ext
  · intro a
    simp only [RingHom.comp_apply, backward, evaluate_C, RingHom.id_apply]
    exact DFunLike.congr_fun g.forward_constants a
  · intro x
    have h := g.map_unact constants g.forward (universal (R:=R) (α:=α) (ι:=ι))
    rw [g.forward_constants, g.forward_universal, g.unact_act] at h
    have h' := congrArg (fun d : Decomposition (CoordinateRing R α ι) α ι =>
      d.coordinates x) h
    change ((g.unact constants universal).map g.forward).coordinates x =
      (universal (R:=R) (α:=α) (ι:=ι)).coordinates x at h'
    rw [universal_coordinates] at h'
    rcases x with ⟨s,m,a⟩
    cases m <;>
      simpa [RingHom.comp_apply, backward, evaluate_X,
        Decomposition.map, Decomposition.coordinates] using h'

private theorem comp_backward_forward :
    g.backward.comp g.forward = RingHom.id (CoordinateRing R α ι) := by
  apply Brent.BinaryScheme.hom_ext
  · intro a
    simp only [RingHom.comp_apply, forward, evaluate_C, RingHom.id_apply]
    exact DFunLike.congr_fun g.backward_constants a
  · intro x
    have h := g.map_act constants g.backward (universal (R:=R) (α:=α) (ι:=ι))
    rw [g.backward_constants, g.backward_universal, g.act_unact] at h
    have h' := congrArg (fun d : Decomposition (CoordinateRing R α ι) α ι =>
      d.coordinates x) h
    change ((g.act constants universal).map g.backward).coordinates x =
      (universal (R:=R) (α:=α) (ι:=ι)).coordinates x at h'
    rw [universal_coordinates] at h'
    rcases x with ⟨s,m,a⟩
    cases m <;>
      simpa [RingHom.comp_apply, forward, evaluate_X,
        Decomposition.map, Decomposition.coordinates] using h'

/-- Actual quotient-ring automorphism of the connected action. -/
noncomputable def coordinateEquiv : CoordinateRing R α ι ≃+* CoordinateRing R α ι :=
  { g.forward with
    invFun := g.backward
    left_inv := fun x => DFunLike.congr_fun g.comp_backward_forward x
    right_inv := fun x => DFunLike.congr_fun g.comp_forward_backward x }

theorem evaluate_comp {S : Type*} [CommRing S] (f : R →+* S) (d : Decomposition S α ι) (hd : d.Solves) :
    (evaluate f d hd).comp g.coordinateEquiv.toRingHom =
      evaluate f (g.act f d) (g.act_solves f hd) := by
  apply Brent.BinaryScheme.hom_ext
  · intro a
    change evaluate f d hd (g.forward (Ideal.Quotient.mk _ (C a))) = _
    rw [forward, evaluate_C, evaluate_C]
    exact evaluate_C f d hd a
  · intro x
    have hc : (evaluate f d hd).comp (constants (R:=R) (α:=α) (ι:=ι)) = f := by
      ext a
      exact evaluate_C f d hd a
    have h := g.map_act constants (evaluate f d hd)
      (universal (R:=R) (α:=α) (ι:=ι))
    rw [hc, universal_map_evaluate] at h
    have h' := congrArg (fun d : Decomposition S α ι => d.coordinates x) h
    rcases x with ⟨s,m,a⟩
    cases m <;> simpa [RingHom.comp_apply, coordinateEquiv, forward,
      evaluate_X, Decomposition.map, Decomposition.coordinates] using h'

/-- Local equivalence at residue marks, including the integral binary marks
once the prescribed vertex matrices have been lifted as units. -/
noncomputable def localEquiv {k : Type*} [Field k] (f : R →+* k)
    (d : Decomposition k α ι) (hd : d.Solves) :
    ResidueMarkedRing (evaluate f (g.act f d) (g.act_solves f hd)) ≃+*
      ResidueMarkedRing (evaluate f d hd) :=
  markedLocalEquiv g.coordinateEquiv _ _ (g.evaluate_comp f d hd)

end ConnectedAction
end Brent.BinaryScheme
