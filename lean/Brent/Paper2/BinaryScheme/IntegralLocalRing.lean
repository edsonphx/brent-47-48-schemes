import Brent.Paper2.BinaryScheme.IntegralObstruction
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The actual integral ordered equation scheme at a binary residue mark.
Localizing Z at (2) first is unnecessary: at the marked prime all odd
integers are already units. The residue map below is not a chosen
external local-ring model. -/
namespace Brent.Paper2.BinaryScheme
open Brent.BinaryScheme
open MvPolynomial IsLocalRing

abbrev IntCoordinateRing := CoordinateRing Int Vertex Term47

noncomputable def integralMark (p : BinaryPoint) : IntCoordinateRing →+* ZMod 2 :=
  evaluate (Int.castRingHom (ZMod 2)) (binary p) (binary_solves p)

instance integralMark_prime (p : BinaryPoint) :
    (RingHom.ker (integralMark p)).IsPrime :=
  RingHom.ker_isPrime _

noncomputable abbrev IntegralBinaryLocalRing (p : BinaryPoint) :=
  Localization.AtPrime (RingHom.ker (integralMark p))

private theorem mark_units (p : BinaryPoint)
    (s : (RingHom.ker (integralMark p)).primeCompl) :
    IsUnit (integralMark p s) :=
  (isUnit_iff_ne_zero).mpr s.2

noncomputable def integralResidue (p : BinaryPoint) :
    IntegralBinaryLocalRing p →+* ZMod 2 :=
  IsLocalization.lift (M:=(RingHom.ker (integralMark p)).primeCompl) (mark_units p)

theorem integralResidue_comp (p : BinaryPoint) :
    (integralResidue p).comp (algebraMap IntCoordinateRing (IntegralBinaryLocalRing p)) =
      integralMark p := by
  ext x
  exact IsLocalization.lift_eq _ _

theorem integralResidue_ker (p : BinaryPoint) :
    RingHom.ker (integralResidue p) = maximalIdeal (IntegralBinaryLocalRing p) := by
  apply (Localization.AtPrime.eq_maximalIdeal_iff_comap_eq
    (I := RingHom.ker (integralMark p))).mp
  rw [RingHom.comap_ker, integralResidue_comp]

theorem integralResidue_unit (p : BinaryPoint)
    (x : IntegralBinaryLocalRing p) (hx : integralResidue p x ≠ 0) : IsUnit x := by
  apply (IsLocalRing.notMem_maximalIdeal (IntegralBinaryLocalRing p)).mp
  rw [← integralResidue_ker, RingHom.mem_ker]
  exact hx

noncomputable def universalIntegral (p : BinaryPoint) :
    Decomposition (IntegralBinaryLocalRing p) Vertex Term47 :=
  (universal (R:=Int)).map (algebraMap IntCoordinateRing (IntegralBinaryLocalRing p))

theorem universalIntegral_solves (p : BinaryPoint) : (universalIntegral p).Solves :=
  Decomposition.solves_map _ universal_solves

theorem universalIntegral_residue (p : BinaryPoint) :
    (universalIntegral p).map (integralResidue p) =
      binaryOver (RingHom.id (ZMod 2)) p := by
  apply Decomposition.eq_of_components <;> funext s a
  · change integralResidue p (algebraMap _ _ (Ideal.Quotient.mk _ (X (s,.u,a)))) = _
    rw [← RingHom.comp_apply, integralResidue_comp]
    exact evaluate_X _ _ _ (s,.u,a)
  · change integralResidue p (algebraMap _ _ (Ideal.Quotient.mk _ (X (s,.v,a)))) = _
    rw [← RingHom.comp_apply, integralResidue_comp]
    exact evaluate_X _ _ _ (s,.v,a)
  · change integralResidue p (algebraMap _ _ (Ideal.Quotient.mk _ (X (s,.w,a)))) = _
    rw [← RingHom.comp_apply, integralResidue_comp]
    exact evaluate_X _ _ _ (s,.w,a)

theorem integral_two_mem_maximal_sq (p : BinaryPoint) :
    (2 : IntegralBinaryLocalRing p) ∈ (maximalIdeal (IntegralBinaryLocalRing p))^2 := by
  rw [← integralResidue_ker]
  exact two_mem_residue_sq p (integralResidue p) (RingHom.id _)
    (integralResidue_unit p) (universalIntegral p) (universalIntegral_solves p)
    (universalIntegral_residue p)

end Brent.Paper2.BinaryScheme
