import Brent.Paper2.Residual.GradedSpectralCoordinates
import Brent.Paper2.Nonlinear.InterleavedParityBasis

/-! Recover both original four-column row bases from graded cyclicity.

The matrix `krylov G * R` is invertible whenever the selected original
Krylov row is cyclic and the original receiving reference is invertible.
Its parity support identifies its two blocks exactly with the existing
`rowBasis` definition, so no further row-basis determinant is an input.
-/
namespace Brent.Paper2.Residual.GradedKrylovBasis
open Nonlinear RelativeSpectralCoordinates

section Algebra
variable {F : Type*} [CommRing F]

/-- The original four-column row bases are units as a consequence of
the original eight-dimensional cyclicity and receiving reference unit. -/
theorem rowBasis_isUnit (G R : M F)
    (hG : Graded 1 G) (hR : Graded 0 R)
    (hcyc : IsUnit (krylov G)) (hu : IsUnit R) (e : Fin 2) :
    IsUnit (rowBasis G R e) := by
  let P := krylov G*R
  have hP : IsUnit P := hcyc.mul hu
  have hs : ∀ i j : Fin 8, i.val%2≠j.val/4 → P i j=0 := by
    intro i j hij
    change (G^i.val*R) 0 j=0
    apply graded_mul (graded_pow G hG i.val) hR 0 j
    have hj := j.isLt
    omega
  have hb := InterleavedParityBasis.parityBlock_isUnit P hP hs e
  have he : InterleavedParityBasis.parityBlock P e=rowBasis G R e := by
    ext i j
    rfl
  rwa [he] at hb

end Algebra
end Brent.Paper2.Residual.GradedKrylovBasis
