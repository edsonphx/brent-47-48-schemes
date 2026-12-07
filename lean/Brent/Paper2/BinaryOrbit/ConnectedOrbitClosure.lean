import Brent.Paper2.BinaryOrbit.OrbitOpenness
import Brent.Paper2.BinaryOrbit.FormalSmoothness
import Mathlib.Tactic.NoncommRing

/-! Close the distinction between a two-action expression and the
orbit of a single connected group element. The multiplication below
uses the repository's contragredient convention for U,V and W.
It also transports a basic open at a representative to every point
of its actual connected orbit. -/
namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme
noncomputable section

section Composition
variable {R : Type*} [CommRing R]
abbrev M := Matrix Vertex Vertex R

theorem basis_comp (d : Decomposition R Vertex Term47)
    (P Q T P' Q' T' : (M (R:=R))ˣ) :
    (d.changeBasis P Q T).changeBasis P' Q' T' =
      d.changeBasis (P*P') (Q*Q') (T*T') := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  · change (P'.val.transpose * (P.val.transpose *
      (fun i j => d.u s (i,j)) * Q.inv.transpose) * Q'.inv.transpose) a.1 a.2 =
        ((P.val*P'.val).transpose * (fun i j => d.u s (i,j)) *
          (Q'.inv*Q.inv).transpose) a.1 a.2
    simp only [Matrix.transpose_mul]
    congr 1
    noncomm_ring
  · change (Q'.val.transpose * (Q.val.transpose *
      (fun i j => d.v s (i,j)) * T.inv.transpose) * T'.inv.transpose) a.1 a.2 =
        ((Q.val*Q'.val).transpose * (fun i j => d.v s (i,j)) *
          (T'.inv*T.inv).transpose) a.1 a.2
    simp only [Matrix.transpose_mul]
    congr 1
    noncomm_ring
  · change (P'.inv * (P.inv * (fun i j => d.w s (i,j)) * T.val) * T'.val) a.1 a.2 =
      ((P'.inv*P.inv) * (fun i j => d.w s (i,j)) * (T.val*T'.val)) a.1 a.2
    congr 1
    noncomm_ring

theorem rescale_comp (d : Decomposition R Vertex Term47)
    (l m l' m' : Term47 → Rˣ) :
    (d.rescale l m).rescale l' m' =
      d.rescale (fun s => l s * l' s) (fun s => m s * m' s) := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  · change (l' s).val*((l s).val*d.u s a) = ((l s).val*(l' s).val)*d.u s a
    ring
  · change (m' s).val*((m s).val*d.v s a) = ((m s).val*(m' s).val)*d.v s a
    ring
  · change (l' s).inv*(m' s).inv*((l s).inv*(m s).inv*d.w s a) =
      ((l' s).inv*(l s).inv)*((m' s).inv*(m s).inv)*d.w s a
    ring

theorem rescale_basis_comm (d : Decomposition R Vertex Term47)
    (l m : Term47 → Rˣ) (P Q T : (M (R:=R))ˣ) :
    (d.rescale l m).changeBasis P Q T =
      (d.changeBasis P Q T).rescale l m := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  · change (P.val.transpose * ((l s).val •
      (fun i j => d.u s (i,j) : Matrix Vertex Vertex R)) * Q.inv.transpose) a.1 a.2 =
        (l s).val*(P.val.transpose * (fun i j => d.u s (i,j)) * Q.inv.transpose) a.1 a.2
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  · change (Q.val.transpose * ((m s).val •
      (fun i j => d.v s (i,j) : Matrix Vertex Vertex R)) * T.inv.transpose) a.1 a.2 =
        (m s).val*(Q.val.transpose * (fun i j => d.v s (i,j)) * T.inv.transpose) a.1 a.2
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  · change (P.inv * (((l s).inv*(m s).inv) •
      (fun i j => d.w s (i,j) : Matrix Vertex Vertex R)) * T.val) a.1 a.2 =
        ((l s).inv*(m s).inv)*(P.inv * (fun i j => d.w s (i,j)) * T.val) a.1 a.2
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl

abbrev Action := Brent.BinaryScheme.ConnectedAction R Vertex Term47

private theorem matrix_units_id (u : (Matrix Vertex Vertex R)ˣ) :
    Units.map (RingHom.id R).mapMatrix.toMonoidHom u = u := by
  apply Units.ext
  ext i j
  rfl

private theorem scalar_units_id (u : Rˣ) :
    Units.map (RingHom.id R).toMonoidHom u = u := by
  apply Units.ext
  rfl

theorem act_id (g : Action (R:=R)) (d : Decomposition R Vertex Term47) :
    g.act (RingHom.id R) d =
      (d.changeBasis g.P g.Q g.T).rescale g.l g.m := by
  simp only [Brent.BinaryScheme.ConnectedAction.act,matrix_units_id,scalar_units_id]

theorem unact_id (g : Action (R:=R)) (d : Decomposition R Vertex Term47) :
    g.unact (RingHom.id R) d =
      (d.rescale (fun s => (g.l s)⁻¹) (fun s => (g.m s)⁻¹)).changeBasis
        g.P⁻¹ g.Q⁻¹ g.T⁻¹ := by
  simp only [Brent.BinaryScheme.ConnectedAction.unact,matrix_units_id,scalar_units_id]

def composeAction (g h : Action (R:=R)) : Action (R:=R) :=
  ⟨g.P*h.P,g.Q*h.Q,g.T*h.T,fun s => g.l s*h.l s,fun s => g.m s*h.m s⟩

def inverseAction (g : Action (R:=R)) : Action (R:=R) :=
  ⟨g.P⁻¹,g.Q⁻¹,g.T⁻¹,fun s => (g.l s)⁻¹,fun s => (g.m s)⁻¹⟩

def identityAction : Action (R:=R) := ⟨1,1,1,fun _ => 1,fun _ => 1⟩

theorem composeAction_act (g h : Action (R:=R)) (d : Decomposition R Vertex Term47) :
    (composeAction g h).act (RingHom.id R) d =
      h.act (RingHom.id R) (g.act (RingHom.id R) d) := by
  simp only [act_id,composeAction,rescale_basis_comm,basis_comp,rescale_comp]

theorem inverseAction_act (g : Action (R:=R)) (d : Decomposition R Vertex Term47) :
    (inverseAction g).act (RingHom.id R) d = g.unact (RingHom.id R) d := by
  simp only [act_id,unact_id,inverseAction,rescale_basis_comm]

theorem identityAction_act (d : Decomposition R Vertex Term47) :
    (identityAction (R:=R)).act (RingHom.id R) d = d := by
  rw [act_id]
  change (d.changeBasis 1 1 1).rescale (fun _ => 1) (fun _ => 1) = d
  rw [Decomposition.changeBasis_identity]
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a <;> simp [Decomposition.rescale]

/-- The orbit of a single genuine connected-action element, with no
tangent or formal-parameter relaxation. -/
def ConnectedOrbit (q d : Decomposition R Vertex Term47) : Prop :=
  ∃ g : Action (R:=R), d = g.act (RingHom.id R) q

theorem connectedOrbit_refl (q : Decomposition R Vertex Term47) : ConnectedOrbit q q :=
  ⟨identityAction,(identityAction_act q).symm⟩

theorem connectedOrbit_symm {q d : Decomposition R Vertex Term47}
    (h : ConnectedOrbit q d) : ConnectedOrbit d q := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨inverseAction g,?_⟩
  rw [inverseAction_act,g.unact_act]

theorem connectedOrbit_trans {q d e : Decomposition R Vertex Term47}
    (h : ConnectedOrbit q d) (h' : ConnectedOrbit d e) : ConnectedOrbit q e := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨g',rfl⟩ := h'
  exact ⟨composeAction g g',(composeAction_act g g' q).symm⟩

theorem connectedOrbit_act {q d : Decomposition R Vertex Term47}
    (h : ConnectedOrbit q d) (g : Action (R:=R)) :
    ConnectedOrbit q (g.act (RingHom.id R) d) :=
  connectedOrbit_trans h ⟨g,rfl⟩

end Composition

section Neighborhoods
variable {K : Type} [Field K]

theorem pointEval_translate (g : Action (R:=K))
    (q : Decomposition K Vertex Term47) (hq : q.Solves)
    (a : CoordinateRing K Vertex Term47) :
    pointEvalAlg q hq (g.coordinateEquiv a) =
      pointEvalAlg (g.act (RingHom.id K) q) (g.act_solves (RingHom.id K) hq) a := by
  have h := RingHom.congr_fun (g.evaluate_comp (RingHom.id K) q hq) a
  change (pointEvalAlg q hq).toRingHom (g.coordinateEquiv a) =
    (pointEvalAlg (g.act (RingHom.id K) q) (g.act_solves (RingHom.id K) hq)).toRingHom a
  rw [pointEval_eq_actual,pointEval_eq_actual]
  exact h

/-- Exactly the principal-open neighborhood criterion on the actual
affine scheme's K-valued solution set. -/
def OrbitOpenAt (q : Decomposition K Vertex Term47) (_hq : q.Solves)
    (d : Decomposition K Vertex Term47) (hd : d.Solves) : Prop :=
  ∃ a : CoordinateRing K Vertex Term47, pointEvalAlg d hd a ≠ 0 ∧
    ∀ (e : Decomposition K Vertex Term47) (he : e.Solves),
      pointEvalAlg e he a ≠ 0 → ConnectedOrbit q e

theorem translate_orbit_open {q d : Decomposition K Vertex Term47}
    (hq : q.Solves) (hd : d.Solves) (hopen : OrbitOpenAt q hq q hq)
    (horbit : ConnectedOrbit q d) : OrbitOpenAt q hq d hd := by
  obtain ⟨g,rfl⟩ := horbit
  obtain ⟨a,ha,hall⟩ := hopen
  let i := inverseAction g
  have hi : i.act (RingHom.id K) (g.act (RingHom.id K) q) = q := by
    rw [show i = inverseAction g from rfl,inverseAction_act,g.unact_act]
  refine ⟨i.coordinateEquiv a,?_,?_⟩
  · rw [pointEval_translate,hi]
    exact ha
  · intro e he hval
    rw [pointEval_translate] at hval
    have h := hall (i.act (RingHom.id K) e) (i.act_solves (RingHom.id K) he) hval
    have h' := connectedOrbit_act h g
    have heq : g.act (RingHom.id K) (i.act (RingHom.id K) e) = e := by
      rw [show i = inverseAction g from rfl,inverseAction_act,g.act_unact]
    rwa [heq] at h'

variable [IsAlgClosed K]

theorem binary_connected_orbit_open_at_mark (f : ZMod 2 →+* K) (p : BinaryPoint) :
    OrbitOpenAt (binaryOver f p) (binaryOver_solves f p)
      (binaryOver f p) (binaryOver_solves f p) := by
  obtain ⟨a,g0,ha,hall⟩ := binary_orbit_locally_open f p
  refine ⟨a,ha,?_⟩
  intro d hd hval
  obtain ⟨g,hg⟩ := hall d hd hval
  refine ⟨composeAction g (inverseAction g0),?_⟩
  rw [composeAction_act,inverseAction_act]
  exact hg

/-- Every point of each of the five connected binary orbits has an
actual Zariski-basic-open neighborhood lying in the orbit. The sixth
presentation Gamma47-B is included as well. -/
theorem binary_connected_orbit_open_everywhere (f : ZMod 2 →+* K) (p : BinaryPoint)
    (d : Decomposition K Vertex Term47) (hd : d.Solves)
    (h : ConnectedOrbit (binaryOver f p) d) :
    OrbitOpenAt (binaryOver f p) (binaryOver_solves f p) d hd :=
  translate_orbit_open (binaryOver_solves f p) hd
    (binary_connected_orbit_open_at_mark f p) h

end Neighborhoods
end
end Brent.Paper2.BinaryOrbit
