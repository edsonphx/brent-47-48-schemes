import Brent.Formal.FiniteLocalizationComparison
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Exact comparison of the local integer and p-adic coefficient rings
at every finite prime-power order, with compatible transitions and the
coefficient completion itself. This never identifies Z_(p) with Z_p. -/
namespace Brent.Formal.PrimePowerCoefficientComparison
open IsLocalRing
noncomputable section
variable (p : Nat) [Fact p.Prime]

abbrev P : Ideal Int := Ideal.span {(p : Int)}

theorem int_kernel (n : Nat) :
    RingHom.ker (Int.castRingHom (ZMod (p^n))) = (P p)^n := by
  change RingHom.ker (Int.castRingHom (ZMod (p^n))) =
    (Ideal.span {(p : Int)})^n
  rw [Ideal.span_singleton_pow]
  ext z
  change (z : ZMod (p^n)) = 0 ↔ z ∈ Ideal.span {(p : Int)^n}
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Ideal.mem_span_singleton,Nat.cast_pow]

-- Use Mathlib's existing prime-integer ideal instance directly.
local instance prime_maximal : (P p).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime p

abbrev L := Localization.AtPrime (P p)
abbrev mL := maximalIdeal (L p)

def intEquiv (n : Nat) : (Int ⧸ (P p)^n) ≃+* ZMod (p^n) :=
  (Ideal.quotEquivOfEq (int_kernel p n).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f := Int.castRingHom (ZMod (p^n))) ZMod.intCast_surjective)

@[simp] theorem intEquiv_mk (n : Nat) (z : Int) :
    intEquiv p n (Ideal.Quotient.mk _ z) = (z : ZMod (p^n)) := by
  simp [intEquiv]

private theorem denominator_unit (n : Nat) (s : (P p).primeCompl) :
    IsUnit (Int.castRingHom (ZMod (p^n)) (s : Int)) := by
  have h := FiniteLocalizationComparison.quotient_unit (P p) ((P p)^n) le_rfl s
  have h' := h.map (intEquiv p n).toRingHom
  change IsUnit (intEquiv p n (Ideal.Quotient.mk _ (s : Int))) at h'
  rwa [intEquiv_mk] at h'

def localReduction (n : Nat) : L p →+* ZMod (p^n) :=
  FiniteLocalizationComparison.localizedMap (P p).primeCompl
    (Int.castRingHom (ZMod (p^n))) (denominator_unit p n)

@[simp] theorem localReduction_algebraMap (n : Nat) (z : Int) :
    localReduction p n (algebraMap Int (L p) z) = (z : ZMod (p^n)) :=
  IsLocalization.lift_eq _ _

theorem localReduction_surjective (n : Nat) :
    Function.Surjective (localReduction p n) :=
  FiniteLocalizationComparison.localizedMap_surjective (P p).primeCompl
    (Int.castRingHom (ZMod (p^n))) (denominator_unit p n)
    ZMod.intCast_surjective

theorem localReduction_kernel (n : Nat) :
    RingHom.ker (localReduction p n) = (mL p)^n := by
  change RingHom.ker (localReduction p n) = (maximalIdeal (L p))^n
  rw [localReduction,FiniteLocalizationComparison.localizedMap_kernel,
    int_kernel,Ideal.map_pow,Localization.AtPrime.map_eq_maximalIdeal]

def localEquiv (n : Nat) : (L p ⧸ (mL p)^n) ≃+* ZMod (p^n) :=
  (Ideal.quotEquivOfEq (localReduction_kernel p n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f:=localReduction p n)
      (localReduction_surjective p n))

@[simp] theorem localEquiv_mk (n : Nat) (a : L p) :
    localEquiv p n (Ideal.Quotient.mk _ a) = localReduction p n a := by
  simp [localEquiv]

theorem localReduction_compatible {m n : Nat} (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))).comp
      (localReduction p n) = localReduction p m := by
  apply IsLocalization.ringHom_ext (P p).primeCompl
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply,localReduction_algebraMap,map_intCast]

theorem localEquiv_compatible {m n : Nat} (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))).comp (localEquiv p n).toRingHom =
      (localEquiv p m).toRingHom.comp (Ideal.Quotient.factorPow (mL p) h) := by
  apply RingHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
      (localEquiv p n (Ideal.Quotient.mk _ a)) =
    localEquiv p m (Ideal.Quotient.factorPow (mL p) h (Ideal.Quotient.mk _ a))
  rw [show Ideal.Quotient.factorPow (mL p) h (Ideal.Quotient.mk _ a) =
    Ideal.Quotient.mk _ a from rfl,localEquiv_mk,localEquiv_mk]
  exact RingHom.congr_fun (localReduction_compatible p h) a

abbrev mP := maximalIdeal (PadicInt p)

theorem padicReduction_kernel (n : Nat) :
    RingHom.ker (PadicInt.toZModPow n : PadicInt p →+* ZMod (p^n)) = (mP p)^n := by
  change RingHom.ker (PadicInt.toZModPow n : PadicInt p →+* ZMod (p^n)) =
    (maximalIdeal (PadicInt p))^n
  rw [PadicInt.ker_toZModPow,PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow]

theorem padicReduction_surjective (n : Nat) :
    Function.Surjective (PadicInt.toZModPow n : PadicInt p →+* ZMod (p^n)) := by
  intro a
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective a
  exact ⟨(z : PadicInt p),map_intCast _ _⟩

def padicEquiv (n : Nat) : (PadicInt p ⧸ (mP p)^n) ≃+* ZMod (p^n) :=
  (Ideal.quotEquivOfEq (padicReduction_kernel p n).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (padicReduction_surjective p n))

@[simp] theorem padicEquiv_mk (n : Nat) (a : PadicInt p) :
    padicEquiv p n (Ideal.Quotient.mk _ a) = PadicInt.toZModPow n a := by
  simp [padicEquiv]

/-- Exact isomorphism of the finite coefficient quotients. -/
def coefficientEquiv (n : Nat) :
    (L p ⧸ (mL p)^n) ≃+* (PadicInt p ⧸ (mP p)^n) :=
  (localEquiv p n).trans (padicEquiv p n).symm

theorem padicEquiv_compatible {m n : Nat} (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))).comp (padicEquiv p n).toRingHom =
      (padicEquiv p m).toRingHom.comp (Ideal.Quotient.factorPow (mP p) h) := by
  apply RingHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
      (padicEquiv p n (Ideal.Quotient.mk _ a)) =
    padicEquiv p m (Ideal.Quotient.factorPow (mP p) h (Ideal.Quotient.mk _ a))
  rw [show Ideal.Quotient.factorPow (mP p) h (Ideal.Quotient.mk _ a) =
    Ideal.Quotient.mk _ a from rfl,padicEquiv_mk,padicEquiv_mk]
  exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) a

theorem coefficientEquiv_compatible {m n : Nat} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (mP p) h).comp (coefficientEquiv p n).toRingHom =
      (coefficientEquiv p m).toRingHom.comp (Ideal.Quotient.factorPow (mL p) h) := by
  apply RingHom.ext
  intro z
  apply (padicEquiv p m).injective
  have h1 := RingHom.congr_fun (padicEquiv_compatible p h) (coefficientEquiv p n z)
  have h2 := RingHom.congr_fun (localEquiv_compatible p h) z
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
      (padicEquiv p n (coefficientEquiv p n z)) =
    padicEquiv p m (Ideal.Quotient.factorPow (mP p) h (coefficientEquiv p n z)) at h1
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m)) (localEquiv p n z) =
    localEquiv p m (Ideal.Quotient.factorPow (mL p) h z) at h2
  change padicEquiv p m (Ideal.Quotient.factorPow (mP p) h (coefficientEquiv p n z)) =
    padicEquiv p m (coefficientEquiv p m (Ideal.Quotient.factorPow (mL p) h z))
  rw [← h1]
  simpa [coefficientEquiv] using h2

section Completion

private theorem eval_transition {R : Type*} [CommRing R] (I : Ideal R)
    {m n : Nat} (h : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk,AdicCompletion.evalₐ_mk]
  change Ideal.Quotient.mk (I^m) (a.val n) = Ideal.Quotient.mk (I^m) (a.val m)
  exact AdicCompletion.Ideal.mk_eq_mk I h a

abbrev LocalCompletion := AdicCompletion (mL p) (L p)

def coefficientEval (n : Nat) : LocalCompletion p →+* ZMod (p^n) :=
  (localEquiv p n).toRingHom.comp (AdicCompletion.evalₐ (mL p) n).toRingHom

theorem coefficientEval_compatible (m n : Nat) (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))).comp (coefficientEval p n) =
      coefficientEval p m := by
  apply RingHom.ext
  intro x
  have he := RingHom.congr_fun (localEquiv_compatible p h)
    (AdicCompletion.evalₐ (mL p) n x)
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
      (localEquiv p n (AdicCompletion.evalₐ (mL p) n x)) =
    localEquiv p m (Ideal.Quotient.factorPow (mL p) h (AdicCompletion.evalₐ (mL p) n x)) at he
  rw [eval_transition] at he
  exact he

def toPadicCompletion : LocalCompletion p →+* PadicInt p :=
  PadicInt.lift (coefficientEval_compatible p)

theorem toPadicCompletion_spec (n : Nat) (x : LocalCompletion p) :
    PadicInt.toZModPow n (toPadicCompletion p x) = coefficientEval p n x :=
  RingHom.congr_fun (PadicInt.lift_spec (coefficientEval_compatible p) n) x

def fromPadicLevel (n : Nat) : PadicInt p →+* (L p ⧸ (mL p)^n) :=
  (localEquiv p n).symm.toRingHom.comp (PadicInt.toZModPow n)

theorem fromPadicLevel_compatible {m n : Nat} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (mL p) h).comp (fromPadicLevel p n) =
      fromPadicLevel p m := by
  apply RingHom.ext
  intro a
  apply (localEquiv p m).injective
  have he := RingHom.congr_fun (localEquiv_compatible p h) (fromPadicLevel p n a)
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))
      (localEquiv p n (fromPadicLevel p n a)) =
    localEquiv p m (Ideal.Quotient.factorPow (mL p) h (fromPadicLevel p n a)) at he
  change localEquiv p m (Ideal.Quotient.factorPow (mL p) h (fromPadicLevel p n a)) =
    localEquiv p m (fromPadicLevel p m a)
  rw [← he]
  simpa [fromPadicLevel] using RingHom.congr_fun
    (PadicInt.zmod_cast_comp_toZModPow m n h) a

def fromPadicCompletion : PadicInt p →+* LocalCompletion p :=
  AdicCompletion.liftRingHom (mL p) (fromPadicLevel p) (fromPadicLevel_compatible p)

theorem fromPadicCompletion_spec (n : Nat) (a : PadicInt p) :
    AdicCompletion.evalₐ (mL p) n (fromPadicCompletion p a) = fromPadicLevel p n a :=
  AdicCompletion.evalₐ_liftRingHom _ _ _ _ _

theorem left_inverse (x : LocalCompletion p) :
    fromPadicCompletion p (toPadicCompletion p x) = x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [fromPadicCompletion_spec]
  apply (localEquiv p n).injective
  change localEquiv p n ((localEquiv p n).symm
    (PadicInt.toZModPow n (toPadicCompletion p x))) = _
  rw [RingEquiv.apply_symm_apply,toPadicCompletion_spec]
  rfl

theorem right_inverse (a : PadicInt p) :
    toPadicCompletion p (fromPadicCompletion p a) = a := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [toPadicCompletion_spec]
  change localEquiv p n (AdicCompletion.evalₐ (mL p) n (fromPadicCompletion p a)) = _
  rw [fromPadicCompletion_spec]
  exact (localEquiv p n).apply_symm_apply _

/-- The actual coefficient completion is the p-adic integer ring. -/
def completionEquiv : LocalCompletion p ≃+* PadicInt p :=
  { toPadicCompletion p with
    invFun := fromPadicCompletion p
    left_inv := left_inverse p
    right_inv := right_inverse p }

end Completion
end
end Brent.Formal.PrimePowerCoefficientComparison
