import Brent.Paper2.BinaryScheme.RamifiedObstruction

/-! Actual integral reduction is an isomorphism once the all-order
characteristic-two identity has been proved. State the lift obstruction
for arbitrary local rings with the canonical residue map, not just DVRs. -/
namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme IsLocalRing

noncomputable section

theorem integralReduce_injective (p : BinaryPoint) : Function.Injective (localReduce p) := by
  apply (RingHom.injective_iff_ker_eq_bot (localReduce p)).mpr
  rw [localReduce_kernel,integral_two_eq_zero]
  simp

def integralLocalEquiv (p : BinaryPoint) : IntegralBinaryLocalRing p ≃+* BinaryLocalRing p :=
  RingEquiv.ofBijective (localReduce p)
    ⟨integralReduce_injective p,localReduce_surjective p⟩

@[simp] theorem integralLocalEquiv_apply (p : BinaryPoint) (a : IntegralBinaryLocalRing p) :
    integralLocalEquiv p a = localReduce p a := rfl

/-- The actual marked integral ring, not its reduced model, has the
same dimension as the binary ring. -/
theorem integralLocal_dimension (p : BinaryPoint) :
    ringKrullDim (IntegralBinaryLocalRing p) = 139 := by
  rw [ringKrullDim_eq_of_ringEquiv (integralLocalEquiv p)]
  exact Brent.Paper2.Orbit.binary_localDimension_eq_139 p

/-- No exact lift into any ring satisfying the residue-unit condition and
having nonzero 2. This is strictly stronger than the characteristic-zero
specialization and contains all ramification indices and residue extensions. -/
theorem no_lift_two_ne_zero {R K : Type*} [CommRing R] [Field K]
    (p : BinaryPoint) (rho : R →+* K) (f : ZMod 2 →+* K)
    (d : Decomposition R Vertex Term47) (hd : d.Solves)
    (hm : d.map rho = binaryOver f p)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) (h2 : (2 : R) ≠ 0) : False :=
  h2 (lift_two_eq_zero p rho f d hd hm hunit)

/-- Arbitrary local rings with their actual residue field, including
ramified DVRs and arbitrary residue-field extensions. -/
theorem local_lift_two_eq_zero {R : Type} [CommRing R] [IsLocalRing R]
    (p : BinaryPoint) (f : ZMod 2 →+* ResidueField R)
    (d : Decomposition R Vertex Term47) (hd : d.Solves)
    (hm : d.map (residue R) = binaryOver f p) : (2 : R) = 0 :=
  lift_two_eq_zero p (residue R) f d hd hm
    (fun a ha => (residue_ne_zero_iff_isUnit a).mp ha)

theorem no_mixed_characteristic_local_lift {R : Type} [CommRing R] [IsLocalRing R]
    [CharZero R] (p : BinaryPoint) (f : ZMod 2 →+* ResidueField R) :
    ¬ ∃ d : Decomposition R Vertex Term47,
      d.Solves ∧ d.map (residue R) = binaryOver f p := by
  rintro ⟨d,hd,hm⟩
  exact (by norm_num : (2 : R) ≠ 0) (local_lift_two_eq_zero p f d hd hm)

end
end Brent.Paper2.BinaryOrbit
