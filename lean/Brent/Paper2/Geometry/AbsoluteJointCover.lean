import Brent.Paper2.Geometry.AbsoluteCommonCover

/-! Simultaneous ordered root cover for the two actual aggregate
generators. Both frames live in one marked local ring, with strict
prime contraction to the absolute image and its actual dimension
lower bound. This avoids combining two unrelated local extensions. -/
namespace Brent.Paper2.Geometry.AbsoluteJointCover
open scoped BigOperators
open Polynomial OrderedEtaleCover LocalSpectralRecovery
open AbsoluteMarkedSpectra AffinePrimeImage
open Spectral RootPolynomial
noncomputable section

variable (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)

structure Cover where
  R : Type
  [ring : CommRing R]
  f : A →+* R
  residue : R →+* Rat
  residue_base : ∀ x, residue (f x)=rho hr x
  reflect : ∀ x, IsUnit (residue x) → IsUnit x
  roots : Fin 2 → Fin 8 → R
  root_mark : ∀ g i, residue (roots g i)=mu g i
  separated : ∀ g i j, i≠j → IsUnit (roots g i-roots g j)
  frame : Fin 2 → (M R)ˣ
  frame_mark : ∀ g,(frame g : M R).map residue=(eigenUnit g : M Rat)
  diagonalize : ∀ g,(↑(frame g)⁻¹ : M R)*(generator g).map f*
    (frame g : M R)=Matrix.diagonal (roots g)
  strict : StrictMono (PrimeSpectrum.comap f)
  dimension : (9 : WithBot ℕ∞) ≤ ringKrullDim R

attribute [instance] Cover.ring

/-- Forget only the algebra structure of the common ordered cover.
The existing recovery interface is preserved, and the first
eigenframe is transported through the second tower rather than
reconstructed from a separate choice of projectors. -/
def ofCommonCover (c : AbsoluteCommonCover.Cover hr) : Cover hr where
  R := c.R
  ring := inferInstance
  f := c.f.toRingHom
  residue := c.markR.toRingHom
  residue_base := fun x => DFunLike.congr_fun c.marked x
  reflect := c.reflect
  roots := c.roots
  root_mark := c.roots_mark
  separated := AbsoluteCommonCover.root_difference hr c
  frame := c.basis
  frame_mark := c.basis_mark
  diagonalize := c.diag
  strict := c.strict
  dimension := c.dim

theorem exists_cover : Nonempty (Cover hr) := by
  obtain ⟨c⟩ := AbsoluteCommonCover.exists_cover hr
  exact ⟨ofCommonCover hr c⟩

/-- Both exact unit references lift to the same cover. -/
theorem reference_unit (c : Cover hr) (g : Fin 2) :
    IsUnit ((ref g).map c.f) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply c.reflect
  have he : ((ref g).map c.f).map c.residue=refMark g := by
    rw [← ref_mark hr g]
    ext i j
    exact c.residue_base _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he]
  exact isUnit_iff_ne_zero.mpr (refMark_det g)

end
end Brent.Paper2.Geometry.AbsoluteJointCover
