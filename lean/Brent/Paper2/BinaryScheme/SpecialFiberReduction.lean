import Brent.Paper2.BinaryScheme.IntegralRegularityBridge
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The characteristic-two fiber of the actual ordered integral scheme,
including the localization at each binary mark. The inverse on the
coordinate quotient is constructed from the universal point, so no
reducedness or injectivity of localization is presumed. -/
namespace Brent.Paper2.BinaryScheme
open Brent.BinaryScheme MvPolynomial IsLocalRing

noncomputable section
abbrev BinaryCoordinateRing := CoordinateRing (ZMod 2) Vertex Term47
abbrev twoIdeal : Ideal IntCoordinateRing := Ideal.span {(2 : IntCoordinateRing)}
abbrev QuotTwo := IntCoordinateRing ⧸ twoIdeal

def reduceCoordinate : IntCoordinateRing →+* BinaryCoordinateRing :=
  evaluate (Int.castRingHom BinaryCoordinateRing)
    (universal (R := ZMod 2)) universal_solves

theorem reduceCoordinate_C (z : Int) :
    reduceCoordinate (Ideal.Quotient.mk _ (C z)) = (z : BinaryCoordinateRing) :=
  evaluate_C _ _ _ z

theorem reduceCoordinate_X (x : Variable Vertex Term47) :
    reduceCoordinate (Ideal.Quotient.mk _ (X x)) = Ideal.Quotient.mk _ (X x) := by
  rw [reduceCoordinate, evaluate_X, universal_coordinates]

private theorem binary_two_zero : (2 : BinaryCoordinateRing) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg
    (algebraMap (ZMod 2) BinaryCoordinateRing) h

private theorem twoIdeal_le_ker : twoIdeal ≤ RingHom.ker reduceCoordinate := by
  rw [twoIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_ofNat]
  exact binary_two_zero

def reducedQuotientMap : QuotTwo →+* BinaryCoordinateRing :=
  Ideal.Quotient.lift twoIdeal reduceCoordinate (fun _ hx => twoIdeal_le_ker hx)

private theorem quotient_two_zero : (2 : QuotTwo) = 0 := by
  rw [← map_ofNat (Ideal.Quotient.mk twoIdeal)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def fiberCoefficients : ZMod 2 →+* QuotTwo :=
  ZMod.castHom (ringChar.dvd (show ((2 : Nat) : QuotTwo) = 0 from quotient_two_zero)) QuotTwo

def fiberUniversal : Decomposition QuotTwo Vertex Term47 :=
  (universal (R := Int)).map (Ideal.Quotient.mk twoIdeal)

theorem fiberUniversal_solves : fiberUniversal.Solves :=
  Decomposition.solves_map _ universal_solves

def fiberBack : BinaryCoordinateRing →+* QuotTwo :=
  evaluate fiberCoefficients fiberUniversal fiberUniversal_solves

theorem fiberBack_X (x : Variable Vertex Term47) :
    fiberBack (Ideal.Quotient.mk _ (X x)) =
      Ideal.Quotient.mk twoIdeal (Ideal.Quotient.mk _ (X x)) := by
  rw [fiberBack, evaluate_X]
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

theorem fiberBack_C (z : Int) :
    fiberBack (Ideal.Quotient.mk _ (C (z : ZMod 2))) = (z : QuotTwo) := by
  rw [fiberBack, evaluate_C, map_intCast]

private theorem mk_int (z : Int) :
    (Ideal.Quotient.mk (brentIdeal Int Vertex Term47)) (C z) = (z : IntCoordinateRing) :=
  map_intCast ((Ideal.Quotient.mk (brentIdeal Int Vertex Term47)).comp MvPolynomial.C) z

private theorem mk_binary_int (z : Int) :
    (Ideal.Quotient.mk (brentIdeal (ZMod 2) Vertex Term47)) (C (z : ZMod 2)) =
      (z : BinaryCoordinateRing) := by
  exact map_intCast ((Ideal.Quotient.mk (brentIdeal (ZMod 2) Vertex Term47)).comp
    (MvPolynomial.C.comp (Int.castRingHom (ZMod 2)))) z

theorem fiberBack_comp_reduce :
    fiberBack.comp reduceCoordinate = Ideal.Quotient.mk twoIdeal := by
  apply Brent.BinaryScheme.hom_ext
  · intro z
    rw [RingHom.comp_apply, reduceCoordinate_C, map_intCast, mk_int, map_intCast]
  · intro x
    rw [RingHom.comp_apply, reduceCoordinate_X, fiberBack_X]

theorem reducedQuotientMap_comp_back :
    reducedQuotientMap.comp fiberBack = RingHom.id BinaryCoordinateRing := by
  apply Brent.BinaryScheme.hom_ext
  · intro b
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective b
    rw [RingHom.comp_apply, fiberBack_C, map_intCast, RingHom.id_apply, mk_binary_int]
  · intro x
    rw [RingHom.comp_apply, fiberBack_X, RingHom.id_apply]
    change reduceCoordinate (Ideal.Quotient.mk _ (X x)) = _
    exact reduceCoordinate_X x

theorem reduceCoordinate_surjective : Function.Surjective reduceCoordinate := by
  intro b
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (fiberBack b)
  refine ⟨a,?_⟩
  have h := RingHom.congr_fun reducedQuotientMap_comp_back b
  change reducedQuotientMap (fiberBack b) = b at h
  rw [← ha] at h
  exact h

theorem reduceCoordinate_kernel : RingHom.ker reduceCoordinate = twoIdeal := by
  apply le_antisymm _ twoIdeal_le_ker
  intro a ha
  have h := RingHom.congr_fun fiberBack_comp_reduce a
  change fiberBack (reduceCoordinate a) = Ideal.Quotient.mk twoIdeal a at h
  rw [RingHom.mem_ker.mp ha, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm

abbrev binaryPrime (p : BinaryPoint) := pointIdeal (binary p) (binary_solves p)
abbrev integralPrime (p : BinaryPoint) := RingHom.ker (integralMark p)

theorem evaluation_reduce (p : BinaryPoint) :
    (pointEvaluation (binary p) (binary_solves p)).comp reduceCoordinate = integralMark p := by
  apply Brent.BinaryScheme.hom_ext
  · intro z
    rw [RingHom.comp_apply, reduceCoordinate_C, map_intCast, integralMark, evaluate_C]
    rfl
  · intro x
    rw [RingHom.comp_apply, reduceCoordinate_X, integralMark, evaluate_X]
    change MvPolynomial.eval (binary p).coordinates (X x) = _
    simp

theorem reduction_mark (p : BinaryPoint) :
    (binaryPrime p).comap reduceCoordinate = integralPrime p := by
  rw [binaryPrime, pointIdeal, RingHom.comap_ker, evaluation_reduce]
  rfl

private theorem lift_denominator (p : BinaryPoint) (s : (integralPrime p).primeCompl) :
    reduceCoordinate (s : IntCoordinateRing) ∈ (binaryPrime p).primeCompl := by
  intro hs
  apply s.2
  rw [← reduction_mark p]
  exact hs

private theorem reduction_units (p : BinaryPoint) (s : (integralPrime p).primeCompl) :
    IsUnit (((algebraMap BinaryCoordinateRing (BinaryLocalRing p)).comp reduceCoordinate) s) :=
  IsLocalization.map_units (BinaryLocalRing p)
    (⟨reduceCoordinate s, lift_denominator p s⟩ : (binaryPrime p).primeCompl)

def localReduce (p : BinaryPoint) : IntegralBinaryLocalRing p →+* BinaryLocalRing p :=
  IsLocalization.lift (M := (integralPrime p).primeCompl) (reduction_units p)

private theorem lift_preimage_denominator (p : BinaryPoint) (t : (binaryPrime p).primeCompl)
    (s : IntCoordinateRing) (hs : reduceCoordinate s = t) :
    s ∈ (integralPrime p).primeCompl := by
  intro h
  apply t.2
  rw [← hs]
  change s ∈ (binaryPrime p).comap reduceCoordinate
  rwa [reduction_mark p]

theorem localReduce_surjective (p : BinaryPoint) : Function.Surjective (localReduce p) := by
  intro z
  obtain ⟨b,t,rfl⟩ := IsLocalization.exists_mk'_eq (binaryPrime p).primeCompl z
  obtain ⟨a,ha⟩ := reduceCoordinate_surjective b
  obtain ⟨s,hs⟩ := reduceCoordinate_surjective (t : BinaryCoordinateRing)
  let s' : (integralPrime p).primeCompl := ⟨s,lift_preimage_denominator p t s hs⟩
  refine ⟨IsLocalization.mk' (IntegralBinaryLocalRing p) a s',?_⟩
  apply (IsLocalization.lift_mk'_spec (reduction_units p) _ _ _).mpr
  change algebraMap BinaryCoordinateRing (BinaryLocalRing p) (reduceCoordinate a) =
    algebraMap BinaryCoordinateRing (BinaryLocalRing p) (reduceCoordinate s) *
      IsLocalization.mk' (BinaryLocalRing p) b t
  rw [ha,hs]
  exact (IsLocalization.mk'_spec' (BinaryLocalRing p) b t).symm

/-- The proof explicitly clears a further denominator if the reduction of
the numerator is killed only after localization. -/
theorem localReduce_kernel_extended (p : BinaryPoint) :
    RingHom.ker (localReduce p) =
      (RingHom.ker reduceCoordinate).map
        (algebraMap IntCoordinateRing (IntegralBinaryLocalRing p)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq (integralPrime p).primeCompl z
    have hzero : localReduce p (IsLocalization.mk' (IntegralBinaryLocalRing p) a s) = 0 := hz
    have h := (IsLocalization.lift_mk'_spec (reduction_units p) a 0 s).mp hzero
    have hr : algebraMap BinaryCoordinateRing (BinaryLocalRing p) (reduceCoordinate a) = 0 := by
      simpa only [RingHom.comp_apply, mul_zero] using h
    obtain ⟨t,ht⟩ := (IsLocalization.map_eq_zero_iff (binaryPrime p).primeCompl
      (BinaryLocalRing p) (reduceCoordinate a)).mp hr
    obtain ⟨b,hb⟩ := reduceCoordinate_surjective (t : BinaryCoordinateRing)
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨b,lift_preimage_denominator p t b hb,?_⟩
    change reduceCoordinate (b*a) = 0
    rw [map_mul,hb,ht]
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change localReduce p (algebraMap IntCoordinateRing (IntegralBinaryLocalRing p) a) = 0
    rw [localReduce, IsLocalization.lift_eq]
    change algebraMap BinaryCoordinateRing (BinaryLocalRing p) (reduceCoordinate a) = 0
    rw [RingHom.mem_ker.mp ha,map_zero]

theorem localReduce_kernel (p : BinaryPoint) :
    RingHom.ker (localReduce p) = Ideal.span {(2 : IntegralBinaryLocalRing p)} := by
  rw [localReduce_kernel_extended, reduceCoordinate_kernel, twoIdeal,
    Ideal.map_span, Set.image_singleton, map_ofNat]

theorem actual_special_fiber (p : BinaryPoint) :
    Nonempty ((IntegralBinaryLocalRing p ⧸ Ideal.span {(2 : IntegralBinaryLocalRing p)}) ≃+*
      BinaryLocalRing p) :=
  ⟨(Ideal.quotEquivOfEq (localReduce_kernel p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := localReduce p) (localReduce_surjective p))⟩

theorem integral_binary_regular (p : BinaryPoint) :
    IsRegularLocalRing (IntegralBinaryLocalRing p) :=
  integral_regular_of_specialization p (localReduce p) (localReduce_surjective p)
    (localReduce_kernel p)

end
end Brent.Paper2.BinaryScheme
