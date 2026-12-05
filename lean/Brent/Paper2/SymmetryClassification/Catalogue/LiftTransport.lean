import Brent.Paper2.BinaryOrbit.ActualSymmetryClassification
import Brent.Paper2.BinaryScheme.RamifiedObstruction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The catalogue transport theorem for actual explicit binary symmetry
witnesses. The coefficient-ring construction works before taking any
reduced structure, and a lift of a vertex matrix need not be unimodular
over Z: invertibility in the local coefficient ring suffices. -/
namespace Brent.Paper2.SymmetryClassification.Catalogue
open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit MvPolynomial

noncomputable section
abbrev BinaryTable := Decomposition (ZMod 2) Vertex Term47
abbrev CR (R : Type*) [CommRing R] := CoordinateRing R Vertex Term47

section LiftUnits
variable {R K : Type*} [CommRing R] [Field K]
variable (rho : R →+* K) (f : ZMod 2 →+* K)
variable (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a)

include hunit in
theorem liftScalar (a : (ZMod 2)ˣ) :
    ∃ b : Rˣ, Units.map rho.toMonoidHom b = Units.map f.toMonoidHom a := by
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (a : ZMod 2)
  have he : rho (z : R) = f (a : ZMod 2) := by
    rw [map_intCast, ← hz, map_intCast]
  have hu : IsUnit (z : R) := hunit _ (by
    rw [he]
    intro hzero
    exact a.isUnit.ne_zero (f.injective (by simpa only [map_zero] using hzero)))
  obtain ⟨b,hb⟩ := hu
  refine ⟨b,Units.ext ?_⟩
  change rho (b : R) = f (a : ZMod 2)
  rw [hb]
  exact he

/-- Entrywise integer representatives give an invertible lift because
the determinant is nonzero after applying the residue homomorphism. -/
include hunit in
theorem liftMatrix (A : (Matrix Vertex Vertex (ZMod 2))ˣ) :
    ∃ B : (Matrix Vertex Vertex R)ˣ,
      Units.map rho.mapMatrix.toMonoidHom B =
        Units.map f.mapMatrix.toMonoidHom A := by
  classical
  choose z hz using (fun i j : Vertex => ZMod.intCast_surjective (A.val i j))
  let M : Matrix Vertex Vertex R := fun i j => (z i j : R)
  have hm : rho.mapMatrix M = f.mapMatrix A.val := by
    ext i j
    change rho (z i j : R) = f (A.val i j)
    rw [map_intCast, ← hz i j, map_intCast]
  have hu : IsUnit M.det := by
    apply hunit
    rw [rho.map_det,hm,← f.map_det]
    intro hzero
    exact (Matrix.isUnits_det_units A).ne_zero
      (f.injective (by simpa only [map_zero] using hzero))
  obtain ⟨B,hB⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hu
  refine ⟨B,Units.ext ?_⟩
  change rho.mapMatrix B.val = f.mapMatrix A.val
  rw [hB]
  exact hm

include hunit in
theorem liftAction (g : ConnectedAction (ZMod 2) Vertex Term47) :
    ∃ G : ConnectedAction R Vertex Term47,
      ∀ d : Decomposition K Vertex Term47, G.act rho d = g.act f d := by
  classical
  obtain ⟨P,hP⟩ := liftMatrix rho f hunit g.P
  obtain ⟨Q,hQ⟩ := liftMatrix rho f hunit g.Q
  obtain ⟨T,hT⟩ := liftMatrix rho f hunit g.T
  choose l hl using (fun s : Term47 => liftScalar rho f hunit (g.l s))
  choose m hm using (fun s : Term47 => liftScalar rho f hunit (g.m s))
  refine ⟨⟨P,Q,T,l,m⟩,?_⟩
  intro d
  simp only [ConnectedAction.act,hP,hQ,hT,hl,hm]

end LiftUnits

private theorem pull_solves_iff
    (g : EquationSymmetry (ZMod 2) Vertex Term47) (d : BinaryTable) :
    d.Solves ↔ (g.pullPoint d).Solves := by
  constructor
  · exact g.pullPoint_solves d
  · intro hd a b c
    let e : EquationIndex Vertex := g.eqs.symm (a,b,c)
    have he : MvPolynomial.eval (g.pullPoint d).coordinates
        (equation (ZMod 2) Vertex Term47 e.1 e.2.1 e.2.2) = 0 := by
      rw [eval_equation,hd e.1 e.2.1 e.2.2,sub_self]
    rw [g.pullPoint_coordinates,← eval_rename,g.preserves e] at he
    have heq : g.eqs e = (a,b,c) := g.eqs.apply_symm_apply _
    rw [heq,eval_equation] at he
    exact sub_eq_zero.mp he

theorem actualEquivalence_solves_iff {d e : BinaryTable}
    (h : ActualEquivalence d e) : d.Solves ↔ e.Solves := by
  induction h with
  | refl d => exact Iff.rfl
  | connected d g =>
    refine ⟨fun hd => g.act_solves (RingHom.id _) hd,?_⟩
    intro he
    have h' := g.unact_solves (RingHom.id _) he
    rw [g.unact_act] at h'
    exact h'
  | rotate d => exact pull_solves_iff (rotation _ _ _) d
  | reverse d => exact pull_solves_iff (reversal _ _ _) d
  | relabel d s => exact pull_solves_iff (termPermutation _ _ _ s) d
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

section Marks
variable {R K : Type*} [CommRing R] [Field K]
variable (rho : R →+* K) (f : ZMod 2 →+* K)

def mark (d : BinaryTable) (hd : d.Solves) : CR R →+* K :=
  evaluate rho (d.map f) (Decomposition.solves_map f hd)

abbrev MarkedLocal (d : BinaryTable) (hd : d.Solves) :=
  ResidueMarkedRing (mark rho f d hd)

private theorem coordinate_map {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (d : Decomposition A Vertex Term47) (x : Variable Vertex Term47) :
    (d.map g).coordinates x = g (d.coordinates x) := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

private theorem evaluate_congr (d e : Decomposition K Vertex Term47)
    (hd : d.Solves) (he : e.Solves) (h : d = e) :
    evaluate rho d hd = evaluate rho e he := by
  cases h
  rfl

/-- The discrete symmetry uses the same variable permutation over both
coefficient rings. This equality is on the entire coordinate quotient. -/
private theorem discrete_mark_comp
    (G : EquationSymmetry R Vertex Term47)
    (g : EquationSymmetry (ZMod 2) Vertex Term47)
    (hv : G.vars = g.vars) (d : BinaryTable) (hd : d.Solves) :
    (mark rho f d hd).comp G.coordinateEquiv.toRingHom =
      mark rho f (g.pullPoint d) (g.pullPoint_solves d hd) := by
  apply Brent.BinaryScheme.hom_ext
  · intro c
    change mark rho f d hd (G.coordinateEquiv (Ideal.Quotient.mk _ (C c))) = _
    rw [G.coordinateEquiv_mk,rename_C]
    simp only [mark,evaluate_C]
  · intro x
    change mark rho f d hd (G.coordinateEquiv (Ideal.Quotient.mk _ (X x))) = _
    rw [G.coordinateEquiv_mk,rename_X]
    simp only [mark,evaluate_X,coordinate_map]
    rw [g.pullPoint_coordinates,Function.comp_apply,hv]

variable (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a)

/-- Every actual binary symmetry word yields a residue-compatible
automorphism of the true ordered coordinate ring over R. No numerical
fingerprint is accepted in place of an ActualEquivalence proof. -/
include hunit in
theorem actualEquivalence_mark_comp {d e : BinaryTable}
    (h : ActualEquivalence d e) :
    ∀ (hd : d.Solves) (he : e.Solves),
      ∃ E : CR R ≃+* CR R,
        (mark rho f d hd).comp E.toRingHom = mark rho f e he := by
  induction h with
  | refl d =>
    intro hd he
    refine ⟨RingEquiv.refl _,?_⟩
    ext x
    rfl
  | connected d g =>
    intro hd he
    obtain ⟨G,hG⟩ := liftAction rho f hunit g
    have hb : G.act rho (d.map f) = (g.act (RingHom.id _) d).map f := by
      rw [hG,g.map_act,RingHom.comp_id]
    refine ⟨G.coordinateEquiv,?_⟩
    exact (G.evaluate_comp rho (d.map f) (Decomposition.solves_map f hd)).trans
      (evaluate_congr rho _ _ _ _ hb)
  | rotate d =>
    intro hd he
    refine ⟨(rotation R Vertex Term47).coordinateEquiv,?_⟩
    exact discrete_mark_comp rho f _ _ rfl d hd
  | reverse d =>
    intro hd he
    refine ⟨(reversal R Vertex Term47).coordinateEquiv,?_⟩
    exact discrete_mark_comp rho f _ _ rfl d hd
  | relabel d s =>
    intro hd he
    refine ⟨(termPermutation R Vertex Term47 s).coordinateEquiv,?_⟩
    exact discrete_mark_comp rho f _ _ rfl d hd
  | symm _ ih =>
    intro hd he
    obtain ⟨E,hE⟩ := ih he hd
    refine ⟨E.symm,?_⟩
    apply RingHom.ext
    intro x
    have hx := RingHom.congr_fun hE (E.symm x)
    simp only [RingHom.comp_apply,RingEquiv.apply_symm_apply] at hx
    exact hx.symm
  | trans h h' ih ih' =>
    intro hd hv
    have he := (actualEquivalence_solves_iff h).mp hd
    obtain ⟨E,hE⟩ := ih hd he
    obtain ⟨F,hF⟩ := ih' he hv
    refine ⟨F.trans E,?_⟩
    apply RingHom.ext
    intro x
    exact (RingHom.congr_fun hE (F x)).trans (RingHom.congr_fun hF x)

include hunit in
theorem actualEquivalence_marked_local {d e : BinaryTable}
    (h : ActualEquivalence d e) (hd : d.Solves) (he : e.Solves) :
    Nonempty (MarkedLocal rho f e he ≃+* MarkedLocal rho f d hd) := by
  obtain ⟨E,hE⟩ := actualEquivalence_mark_comp rho f hunit h hd he
  exact ⟨markedLocalEquiv E _ _ hE⟩

/-- Transport a hypothetical exact lift backwards via the automorphism of
the coordinate quotient. This covers arbitrary residue field extensions
and ramification, without needing to enumerate possible lift parameters. -/
include hunit in
theorem matched_lift_two_eq_zero (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves)
    (D : Decomposition R Vertex Term47) (hD : D.Solves)
    (hres : D.map rho = q.map f) : (2 : R) = 0 := by
  obtain ⟨E,hE⟩ := actualEquivalence_mark_comp rho f hunit h (binary_solves p) hq
  let v : CR R →+* R := evaluate (RingHom.id R) D hD
  have hv : rho.comp v = mark rho f q hq := by
    apply Brent.BinaryScheme.hom_ext
    · intro c
      simp [v,mark,RingHom.comp_apply]
    · intro x
      simp only [RingHom.comp_apply,v,mark,evaluate_X]
      rw [← coordinate_map rho D x,hres]
  let v' : CR R →+* R := v.comp E.symm.toRingHom
  have hr : rho.comp v' = mark rho f (binary p) (binary_solves p) := by
    apply RingHom.ext
    intro x
    have hx := RingHom.congr_fun hE (E.symm x)
    change mark rho f (binary p) (binary_solves p) (E (E.symm x)) =
      mark rho f q hq (E.symm x) at hx
    rw [E.apply_symm_apply] at hx
    exact (RingHom.congr_fun hv (E.symm x)).trans hx.symm
  let D' : Decomposition R Vertex Term47 := (universal (R:=R)).map v'
  have hD' : D'.Solves := Decomposition.solves_map _ universal_solves
  have hres' : D'.map rho = binaryOver f p := by
    apply decomposition_ext <;> funext s a
    · change rho (v' (Ideal.Quotient.mk _ (X (s,.u,a)))) = _
      rw [← RingHom.comp_apply,hr]
      exact evaluate_X _ _ _ (s,.u,a)
    · change rho (v' (Ideal.Quotient.mk _ (X (s,.v,a)))) = _
      rw [← RingHom.comp_apply,hr]
      exact evaluate_X _ _ _ (s,.v,a)
    · change rho (v' (Ideal.Quotient.mk _ (X (s,.w,a)))) = _
      rw [← RingHom.comp_apply,hr]
      exact evaluate_X _ _ _ (s,.w,a)
  exact lift_two_eq_zero p rho f D' hD' hres' hunit

include hunit in
theorem matched_no_lift [CharZero R] (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    ¬ ∃ D : Decomposition R Vertex Term47, D.Solves ∧ D.map rho = q.map f := by
  rintro ⟨D,hD,hres⟩
  exact (by norm_num : (2 : R) ≠ 0) (matched_lift_two_eq_zero rho f hunit p q h hq D hD hres)

end Marks

end
end Brent.Paper2.SymmetryClassification.Catalogue
