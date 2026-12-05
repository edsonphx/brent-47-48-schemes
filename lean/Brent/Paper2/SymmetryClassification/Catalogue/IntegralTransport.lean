import Brent.Paper2.SymmetryClassification.Catalogue.LiftTransport
import Brent.Paper2.BinaryOrbit.IntegralConsequences
import Brent.Paper2.BinaryScheme.SpecialFiberReduction

/-! Actual Z-coordinate quotient localized at an arbitrary matched binary
mark. The global special-fiber quotient theorem is independent of the
choice of mark; its localization is proved here for every actual table.
This avoids substituting a reduced or formal model for the integral ring. -/
namespace Brent.Paper2.SymmetryClassification.Catalogue
open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit MvPolynomial IsLocalRing

noncomputable section

def integerMark (q : BinaryTable) (hq : q.Solves) : IntCoordinateRing →+* ZMod 2 :=
  evaluate (Int.castRingHom (ZMod 2)) q hq

abbrev integerPrime (q : BinaryTable) (hq : q.Solves) :=
  RingHom.ker (integerMark q hq)

instance integerPrime_isPrime (q : BinaryTable) (hq : q.Solves) :
    (integerPrime q hq).IsPrime := RingHom.ker_isPrime _

abbrev IntegerLocal (q : BinaryTable) (hq : q.Solves) :=
  Localization.AtPrime (integerPrime q hq)

abbrev FibrePrime (q : BinaryTable) (hq : q.Solves) := pointIdeal q hq
abbrev FibreLocal (q : BinaryTable) (hq : q.Solves) := PointLocalRing q hq

private theorem integerMark_units (q : BinaryTable) (hq : q.Solves)
    (s : (integerPrime q hq).primeCompl) : IsUnit (integerMark q hq s) :=
  (isUnit_iff_ne_zero).mpr s.2

def integerResidue (q : BinaryTable) (hq : q.Solves) : IntegerLocal q hq →+* ZMod 2 :=
  IsLocalization.lift (M := (integerPrime q hq).primeCompl) (integerMark_units q hq)

theorem integerResidue_comp (q : BinaryTable) (hq : q.Solves) :
    (integerResidue q hq).comp (algebraMap IntCoordinateRing (IntegerLocal q hq)) =
      integerMark q hq := by
  ext x
  exact IsLocalization.lift_eq _ _

theorem integerResidue_kernel (q : BinaryTable) (hq : q.Solves) :
    RingHom.ker (integerResidue q hq) = maximalIdeal (IntegerLocal q hq) := by
  apply (Localization.AtPrime.eq_maximalIdeal_iff_comap_eq (I := integerPrime q hq)).mp
  rw [RingHom.comap_ker,integerResidue_comp]

theorem integerResidue_unit (q : BinaryTable) (hq : q.Solves)
    (x : IntegerLocal q hq) (hx : integerResidue q hq x ≠ 0) : IsUnit x := by
  apply (IsLocalRing.notMem_maximalIdeal (IntegerLocal q hq)).mp
  rw [← integerResidue_kernel,RingHom.mem_ker]
  exact hx

def integerUniversal (q : BinaryTable) (hq : q.Solves) :
    Decomposition (IntegerLocal q hq) Vertex Term47 :=
  (universal (R := Int)).map (algebraMap IntCoordinateRing (IntegerLocal q hq))

theorem integerUniversal_solves (q : BinaryTable) (hq : q.Solves) :
    (integerUniversal q hq).Solves := Decomposition.solves_map _ universal_solves

theorem integerUniversal_residue (q : BinaryTable) (hq : q.Solves) :
    (integerUniversal q hq).map (integerResidue q hq) = q.map (RingHom.id (ZMod 2)) := by
  apply decomposition_ext <;> funext s a
  · change integerResidue q hq (algebraMap _ _ (Ideal.Quotient.mk _ (X (s,.u,a)))) = _
    rw [← RingHom.comp_apply,integerResidue_comp]
    exact evaluate_X _ _ _ (s,.u,a)
  · change integerResidue q hq (algebraMap _ _ (Ideal.Quotient.mk _ (X (s,.v,a)))) = _
    rw [← RingHom.comp_apply,integerResidue_comp]
    exact evaluate_X _ _ _ (s,.v,a)
  · change integerResidue q hq (algebraMap _ _ (Ideal.Quotient.mk _ (X (s,.w,a)))) = _
    rw [← RingHom.comp_apply,integerResidue_comp]
    exact evaluate_X _ _ _ (s,.w,a)

/-- Apply the transported all-order obstruction to the universal integral
point itself, not just to points of a field or a chosen DVR. -/
theorem matched_integer_two_eq_zero (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    (2 : IntegerLocal q hq) = 0 :=
  matched_lift_two_eq_zero (integerResidue q hq) (RingHom.id (ZMod 2))
    (integerResidue_unit q hq) p q h hq (integerUniversal q hq)
    (integerUniversal_solves q hq) (integerUniversal_residue q hq)

theorem evaluation_reduce_at_table (q : BinaryTable) (hq : q.Solves) :
    (pointEvaluation q hq).comp reduceCoordinate = integerMark q hq := by
  apply Brent.BinaryScheme.hom_ext
  · intro z
    rw [RingHom.comp_apply,reduceCoordinate_C,map_intCast,integerMark,evaluate_C]
    rfl
  · intro x
    rw [RingHom.comp_apply,reduceCoordinate_X,integerMark,evaluate_X]
    change MvPolynomial.eval q.coordinates (X x) = _
    simp

theorem reduction_mark_at_table (q : BinaryTable) (hq : q.Solves) :
    (FibrePrime q hq).comap reduceCoordinate = integerPrime q hq := by
  rw [FibrePrime,pointIdeal,RingHom.comap_ker,evaluation_reduce_at_table]
  rfl

private theorem lift_denominator (q : BinaryTable) (hq : q.Solves)
    (s : (integerPrime q hq).primeCompl) :
    reduceCoordinate (s : IntCoordinateRing) ∈ (FibrePrime q hq).primeCompl := by
  intro hs
  apply s.2
  rw [← reduction_mark_at_table q hq]
  exact hs

private theorem reduction_units (q : BinaryTable) (hq : q.Solves)
    (s : (integerPrime q hq).primeCompl) :
    IsUnit (((algebraMap BinaryCoordinateRing (FibreLocal q hq)).comp reduceCoordinate) s) :=
  IsLocalization.map_units (FibreLocal q hq)
    (⟨reduceCoordinate s,lift_denominator q hq s⟩ : (FibrePrime q hq).primeCompl)

def integerReduce (q : BinaryTable) (hq : q.Solves) : IntegerLocal q hq →+* FibreLocal q hq :=
  IsLocalization.lift (M := (integerPrime q hq).primeCompl) (reduction_units q hq)

private theorem lift_preimage_denominator (q : BinaryTable) (hq : q.Solves)
    (t : (FibrePrime q hq).primeCompl) (s : IntCoordinateRing) (hs : reduceCoordinate s = t) :
    s ∈ (integerPrime q hq).primeCompl := by
  intro h
  apply t.2
  rw [← hs]
  change s ∈ (FibrePrime q hq).comap reduceCoordinate
  rwa [reduction_mark_at_table q hq]

theorem integerReduce_surjective (q : BinaryTable) (hq : q.Solves) :
    Function.Surjective (integerReduce q hq) := by
  intro z
  obtain ⟨b,t,rfl⟩ := IsLocalization.exists_mk'_eq (FibrePrime q hq).primeCompl z
  obtain ⟨a,ha⟩ := reduceCoordinate_surjective b
  obtain ⟨s,hs⟩ := reduceCoordinate_surjective (t : BinaryCoordinateRing)
  let s' : (integerPrime q hq).primeCompl := ⟨s,lift_preimage_denominator q hq t s hs⟩
  refine ⟨IsLocalization.mk' (IntegerLocal q hq) a s',?_⟩
  apply (IsLocalization.lift_mk'_spec (reduction_units q hq) _ _ _).mpr
  change algebraMap BinaryCoordinateRing (FibreLocal q hq) (reduceCoordinate a) =
    algebraMap BinaryCoordinateRing (FibreLocal q hq) (reduceCoordinate s) *
      IsLocalization.mk' (FibreLocal q hq) b t
  rw [ha,hs]
  exact (IsLocalization.mk'_spec' (FibreLocal q hq) b t).symm

/-- Clear an additional denominator whenever the reduced numerator is
zero only after localization. The exact global kernel is reused. -/
theorem integerReduce_kernel_extended (q : BinaryTable) (hq : q.Solves) :
    RingHom.ker (integerReduce q hq) =
      (RingHom.ker reduceCoordinate).map
        (algebraMap IntCoordinateRing (IntegerLocal q hq)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq (integerPrime q hq).primeCompl z
    have hz' : integerReduce q hq (IsLocalization.mk' (IntegerLocal q hq) a s) = 0 := hz
    have h := (IsLocalization.lift_mk'_spec (reduction_units q hq) a 0 s).mp hz'
    have hr : algebraMap BinaryCoordinateRing (FibreLocal q hq) (reduceCoordinate a) = 0 := by
      simpa only [RingHom.comp_apply,mul_zero] using h
    obtain ⟨t,ht⟩ := (IsLocalization.map_eq_zero_iff (FibrePrime q hq).primeCompl
      (FibreLocal q hq) (reduceCoordinate a)).mp hr
    obtain ⟨b,hb⟩ := reduceCoordinate_surjective (t : BinaryCoordinateRing)
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    refine ⟨b,lift_preimage_denominator q hq t b hb,?_⟩
    change reduceCoordinate (b*a) = 0
    rw [map_mul,hb,ht]
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change integerReduce q hq (algebraMap IntCoordinateRing (IntegerLocal q hq) a) = 0
    rw [integerReduce,IsLocalization.lift_eq]
    change algebraMap BinaryCoordinateRing (FibreLocal q hq) (reduceCoordinate a) = 0
    rw [RingHom.mem_ker.mp ha,map_zero]

theorem integerReduce_kernel (q : BinaryTable) (hq : q.Solves) :
    RingHom.ker (integerReduce q hq) = Ideal.span {(2 : IntegerLocal q hq)} := by
  rw [integerReduce_kernel_extended,reduceCoordinate_kernel,twoIdeal,
    Ideal.map_span,Set.image_singleton,map_ofNat]

def matched_integer_to_fibre (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    IntegerLocal q hq ≃+* FibreLocal q hq := by
  apply RingEquiv.ofBijective (integerReduce q hq)
  refine ⟨?_,integerReduce_surjective q hq⟩
  apply (RingHom.injective_iff_ker_eq_bot (integerReduce q hq)).mpr
  rw [integerReduce_kernel,matched_integer_two_eq_zero p q h hq]
  simp

section FieldMarks
variable {K : Type*} [Field K] (f : ZMod 2 →+* K)

private theorem field_mark_eq (q : BinaryTable) (hq : q.Solves) :
    mark (RingHom.id K) f q hq = pointEvaluation (q.map f) (Decomposition.solves_map f hq) := by
  apply Brent.BinaryScheme.hom_ext
  · intro a
    simp [mark,pointEvaluation]
  · intro x
    simp [mark,pointEvaluation]

theorem matched_binary_local_iso (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    Nonempty (PointLocalRing (q.map f) (Decomposition.solves_map f hq) ≃+*
      PointLocalRing (binaryOver f p) (binaryOver_solves f p)) := by
  have hh := actualEquivalence_marked_local (RingHom.id K) f
    (fun a ha => (isUnit_iff_ne_zero).mpr ha) h (binary_solves p) hq
  simpa only [MarkedLocal,field_mark_eq,binaryOver] using hh

theorem matched_binary_dimension (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    ringKrullDim (PointLocalRing (q.map f) (Decomposition.solves_map f hq)) = 139 := by
  obtain ⟨e⟩ := matched_binary_local_iso f p q h hq
  rw [ringKrullDim_eq_of_ringEquiv e]
  exact binaryOver_dimension f p

theorem matched_binary_regular (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    IsRegularLocalRing (PointLocalRing (q.map f) (Decomposition.solves_map f hq)) := by
  obtain ⟨e⟩ := matched_binary_local_iso f p q h hq
  letI : IsRegularLocalRing (PointLocalRing (binaryOver f p) (binaryOver_solves f p)) :=
    binaryOver_regular f p
  apply Brent.BinaryScheme.regular_of_small_kernel e.toRingHom e.surjective
  rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
  exact bot_le

end FieldMarks

theorem matched_integer_local_iso (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    Nonempty (IntegerLocal q hq ≃+* IntegralBinaryLocalRing p) := by
  obtain ⟨e⟩ : Nonempty (FibreLocal q hq ≃+* BinaryLocalRing p) :=
    matched_binary_local_iso (RingHom.id (ZMod 2)) p q h hq
  exact ⟨(matched_integer_to_fibre p q h hq).trans
    (e.trans (Brent.Paper2.BinaryOrbit.integralLocalEquiv p).symm)⟩

theorem matched_integer_dimension (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    ringKrullDim (IntegerLocal q hq) = 139 := by
  obtain ⟨e⟩ := matched_integer_local_iso p q h hq
  rw [ringKrullDim_eq_of_ringEquiv e]
  exact Brent.Paper2.BinaryOrbit.integralLocal_dimension p

theorem matched_integer_regular (p : BinaryPoint) (q : BinaryTable)
    (h : ActualEquivalence (binary p) q) (hq : q.Solves) :
    IsRegularLocalRing (IntegerLocal q hq) := by
  obtain ⟨e⟩ := matched_integer_local_iso p q h hq
  letI : IsRegularLocalRing (IntegralBinaryLocalRing p) := integral_binary_regular p
  apply Brent.BinaryScheme.regular_of_small_kernel e.toRingHom e.surjective
  rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]
  exact bot_le

end
end Brent.Paper2.SymmetryClassification.Catalogue
