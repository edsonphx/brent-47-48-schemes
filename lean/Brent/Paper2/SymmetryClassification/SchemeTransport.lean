import Brent.BinaryScheme.ConnectedSymmetry

/-! SYMMETRY_CLASSIFICATION: actual coordinate and marked-local-ring transport.
This module deliberately does not alter the shared import graph.
All declarations are source candidates until kernel checked. -/
namespace Brent.BinaryScheme
open AlgebraicGeometry CategoryTheory MvPolynomial

section Generic
variable {R A : Type*} [CommRing R] [CommRing A]

/-- A ring equivalence acts contravariantly on the actual affine scheme. -/
noncomputable def specIsoOfRingEquiv (e : R ≃+* A) :
    Spec (CommRingCat.of A) ≅ Spec (CommRingCat.of R) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom e.symm.toRingHom ≫
        CommRingCat.ofHom e.toRingHom = 𝟙 _ := by
      ext x
      exact e.apply_symm_apply x
    rw [h, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom e.toRingHom ≫
        CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
      ext x
      exact e.symm_apply_apply x
    rw [h, Spec.map_id]
end Generic

section ConnectedScheme
variable {R α ι : Type*} [CommRing R] [Fintype α] [DecidableEq α] [Fintype ι]

/-- The connected action gives a scheme automorphism over any commutative
coefficient ring; nilpotents are retained by coordinateEquiv. -/
noncomputable def ConnectedAction.schemeIso (g : ConnectedAction R α ι) :
    Spec (CommRingCat.of (CoordinateRing R α ι)) ≅
      Spec (CommRingCat.of (CoordinateRing R α ι)) :=
  specIsoOfRingEquiv g.coordinateEquiv

end ConnectedScheme

section Connected
variable {k α ι : Type*} [Field k] [Fintype α] [DecidableEq α] [Fintype ι]

/-- The universal evaluation at a point over its coefficient field
is precisely the original quotient evaluation. -/
theorem evaluate_id_eq_pointEvaluation (d : Decomposition k α ι) (hd : d.Solves) :
    evaluate (RingHom.id k) d hd = pointEvaluation d hd := by
  apply Brent.BinaryScheme.hom_ext
  · intro a
    rw [evaluate_C]
    simp [pointEvaluation]
  · intro x
    rw [evaluate_X]
    simp [pointEvaluation]

/-- The evaluation compatibility in the original PointLocalRing convention. -/
theorem ConnectedAction.pointEvaluation_comp
    (g : ConnectedAction k α ι) (d : Decomposition k α ι) (hd : d.Solves) :
    (pointEvaluation d hd).comp g.coordinateEquiv.toRingHom =
      pointEvaluation (g.act (RingHom.id k) d) (g.act_solves (RingHom.id k) hd) := by
  simpa only [evaluate_id_eq_pointEvaluation] using
    g.evaluate_comp (RingHom.id k) d hd

/-- Connected action identifies the original marked local rings. -/
noncomputable def ConnectedAction.pointLocalEquiv
    (g : ConnectedAction k α ι) (d : Decomposition k α ι) (hd : d.Solves) :
    PointLocalRing (g.act (RingHom.id k) d) (g.act_solves (RingHom.id k) hd) ≃+*
      PointLocalRing d hd :=
  markedLocalEquiv g.coordinateEquiv _ _ (g.pointEvaluation_comp d hd)

end Connected
end Brent.BinaryScheme
