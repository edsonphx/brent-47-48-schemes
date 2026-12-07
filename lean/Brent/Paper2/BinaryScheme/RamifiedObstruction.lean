import Brent.Paper2.BinaryScheme.OrbitParameterRigidity

/-! Any actual lift to a local coefficient ring with an arbitrary
characteristic-two residue extension induces a map from the marked
integral local ring. Its characteristic-two identity excludes every
characteristic-zero target, without a ramification-index hypothesis. -/
namespace Brent.Paper2.BinaryScheme
open Brent.BinaryScheme MvPolynomial

noncomputable section
variable {R K : Type*} [CommRing R] [Field K]
variable (p : BinaryPoint) (rho : R →+* K) (f : ZMod 2 →+* K)
variable (d : Decomposition R Vertex Term47) (hd : d.Solves)
variable (hm : d.map rho = binaryOver f p)

include hd hm in
private theorem evaluation_residue :
    rho.comp (evaluate (Int.castRingHom R) d hd) = f.comp (integralMark p) := by
  apply Brent.BinaryScheme.hom_ext
  · intro c
    simp only [RingHom.comp_apply,integralMark,evaluate_C,map_intCast] <;> rfl
  · intro x
    simp only [RingHom.comp_apply,integralMark,evaluate_X]
    have h := congrArg (fun a : Decomposition K Vertex Term47 => a.coordinates x) hm
    rcases x with ⟨s,m,a⟩
    cases m <;> exact h

include hd hm in
private theorem denominator_lifts
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a)
    (s : (RingHom.ker (integralMark p)).primeCompl) :
    IsUnit (evaluate (Int.castRingHom R) d hd s) := by
  apply hunit
  intro h
  have he := RingHom.congr_fun (evaluation_residue p rho f d hd hm) (s : IntCoordinateRing)
  change rho (evaluate (Int.castRingHom R) d hd s) = f (integralMark p s) at he
  rw [h] at he
  exact s.2 (f.injective (by simpa using he.symm))

/-- Every local lift has characteristic two. In particular, a
mixed-characteristic DVR, ramified or unramified, is impossible. -/
include hd hm in
theorem lift_two_eq_zero
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) : (2 : R) = 0 := by
  let g : IntegralBinaryLocalRing p →+* R :=
    IsLocalization.lift (M := (RingHom.ker (integralMark p)).primeCompl)
      (denominator_lifts p rho f d hd hm hunit)
  have h := congrArg g (integral_two_eq_zero p)
  simpa only [map_ofNat,map_zero] using h

include hd hm in
theorem no_mixed_characteristic_lift [CharZero R]
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) : False :=
  (by norm_num : (2 : R) ≠ 0) (lift_two_eq_zero p rho f d hd hm hunit)

end
end Brent.Paper2.BinaryScheme
