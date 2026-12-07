import Brent.BinaryScheme.Symmetry
import Mathlib.AlgebraicGeometry.Scheme

/-! Scheme-level realization of the coordinate quotient automorphisms. -/
namespace Brent.BinaryScheme
open AlgebraicGeometry CategoryTheory

variable {R α ι : Type*} [CommRing R] [DecidableEq α] [Fintype ι]

noncomputable def EquationSymmetry.schemeIso (g : EquationSymmetry R α ι) :
    Spec (CommRingCat.of (CoordinateRing R α ι)) ≅
      Spec (CommRingCat.of (CoordinateRing R α ι)) where
  hom := Spec.map (CommRingCat.ofHom g.coordinateEquiv.toRingHom)
  inv := Spec.map (CommRingCat.ofHom g.coordinateEquiv.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom g.coordinateEquiv.symm.toRingHom ≫
        CommRingCat.ofHom g.coordinateEquiv.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact g.coordinateEquiv.apply_symm_apply x
    rw [h, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom g.coordinateEquiv.toRingHom ≫
        CommRingCat.ofHom g.coordinateEquiv.symm.toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact g.coordinateEquiv.symm_apply_apply x
    rw [h, Spec.map_id]

end Brent.BinaryScheme
