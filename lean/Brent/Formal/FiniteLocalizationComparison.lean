import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! At a maximal ideal P, localization does not change a quotient by an
ideal containing P^n. This gives the exact finite-level localization
step in the integral completion comparison, with the original equations
retained in the quotient. -/
namespace Brent.Formal.FiniteLocalizationComparison

noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
variable (M : Submonoid R) (q : R →+* S)
variable (hu : ∀ s : M, IsUnit (q s))

def localizedMap : Localization M →+* S :=
  IsLocalization.lift (M := M) hu

theorem localizedMap_surjective (hq : Function.Surjective q) :
    Function.Surjective (localizedMap M q hu) := by
  intro z
  obtain ⟨r, rfl⟩ := hq z
  exact ⟨algebraMap R (Localization M) r, IsLocalization.lift_eq hu r⟩

theorem localizedMap_kernel :
    RingHom.ker (localizedMap M q hu) =
      (RingHom.ker q).map (algebraMap R (Localization M)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    have hzero : IsLocalization.lift (S := Localization M) hu
        (IsLocalization.mk' (Localization M) r s) = 0 := hz
    have hr : q r = 0 := by
      have h := (IsLocalization.lift_mk'_spec (S := Localization M) hu r 0 s).mp hzero
      simpa only [mul_zero] using h
    apply IsLocalization.mk'_mem_iff.mpr
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hr)
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change localizedMap M q hu (algebraMap R (Localization M) r) = 0
    rw [localizedMap, IsLocalization.lift_eq]
    exact hr

variable (P : Ideal R) [P.IsMaximal] (J : Ideal R)

/-- Every denominator outside P is already a unit in this finite quotient.
The proof uses maximal ideals, not a choice of a finite inverse series. -/
theorem quotient_unit {n : Nat} (hpow : P^n ≤ J) (s : P.primeCompl) :
    IsUnit (Ideal.Quotient.mk J (s : R)) := by
  classical
  by_contra h
  let K : Ideal (R ⧸ J) := Ideal.span {Ideal.Quotient.mk J (s : R)}
  have hK : K ≠ ⊤ := fun ht => h (Ideal.span_singleton_eq_top.mp ht)
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal K hK
  letI : Q.IsMaximal := hQ
  let Q' := Q.comap (Ideal.Quotient.mk J)
  have hQ' : Q'.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  letI : Q'.IsMaximal := hQ'
  have hp : P ≤ Q' := by
    intro x hx
    apply (inferInstance : Q'.IsPrime).mem_of_pow_mem n
    change Ideal.Quotient.mk J (x^n) ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hpow (Ideal.pow_mem_pow hx n))]
    exact Q.zero_mem
  have heq : P = Q' :=
    (inferInstance : P.IsMaximal).eq_of_le hQ'.ne_top hp
  have hs : (s : R) ∈ Q' := hle (Ideal.subset_span (Set.mem_singleton _))
  exact s.2 (heq.symm ▸ hs)

/-- The exact quotient of the marked localization agrees with the
unlocalized finite quotient, without hypotheses on the coefficient field. -/
def quotientEquiv {n : Nat} (hpow : P^n ≤ J) :
    (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) ≃+*
      (R ⧸ J) := by
  let f := localizedMap P.primeCompl (Ideal.Quotient.mk J) (quotient_unit P J hpow)
  have hbase : RingHom.ker (Ideal.Quotient.mk J) = J := by
    ext x
    change Ideal.Quotient.mk J x = 0 ↔ x ∈ J
    exact Ideal.Quotient.eq_zero_iff_mem
  have hf : RingHom.ker f = J.map (algebraMap R (Localization.AtPrime P)) := by
    dsimp [f]
    rw [localizedMap_kernel, hbase]
  exact (Ideal.quotEquivOfEq hf.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := f)
      (localizedMap_surjective P.primeCompl (Ideal.Quotient.mk J)
        (quotient_unit P J hpow) Ideal.Quotient.mk_surjective))


variable {n : Nat} (hpow : P^n ≤ J)

/-- Naturality at localized elements. -/
@[simp] theorem quotientEquiv_mk (x : Localization.AtPrime P) :
    quotientEquiv P J hpow (Ideal.Quotient.mk _ x) =
      localizedMap P.primeCompl (Ideal.Quotient.mk J) (quotient_unit P J hpow) x := by
  simp [quotientEquiv]

/-- The localization comparison is compatible with every transition map
between finite marked quotients. This is a statement about the actual
quotient maps, not just an abstract isomorphism at each order. -/
theorem localizedMap_compatible (K : Ideal R) {m : Nat}
    (hk : P^m ≤ K) (hJK : J ≤ K) :
    (Ideal.Quotient.factor hJK).comp
      (localizedMap P.primeCompl (Ideal.Quotient.mk J) (quotient_unit P J hpow)) =
      localizedMap P.primeCompl (Ideal.Quotient.mk K) (quotient_unit P K hk) := by
  apply IsLocalization.ringHom_ext P.primeCompl
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, localizedMap, IsLocalization.lift_eq,
    Ideal.Quotient.factor_mk]

theorem quotientEquiv_compatible (K : Ideal R) {m : Nat}
    (hk : P^m ≤ K) (hJK : J ≤ K) :
    (Ideal.Quotient.factor hJK).comp (quotientEquiv P J hpow).toRingHom =
      (quotientEquiv P K hk).toRingHom.comp
        (Ideal.Quotient.factor (Ideal.map_mono
          (f := algebraMap R (Localization.AtPrime P)) hJK)) := by
  apply RingHom.ext
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.factor hJK (quotientEquiv P J hpow (Ideal.Quotient.mk _ x)) =
    quotientEquiv P K hk
      (Ideal.Quotient.factor (Ideal.map_mono
        (f := algebraMap R (Localization.AtPrime P)) hJK) (Ideal.Quotient.mk _ x))
  rw [Ideal.Quotient.factor_mk, quotientEquiv_mk, quotientEquiv_mk]
  exact RingHom.congr_fun (localizedMap_compatible P J hpow K hk hJK) x


end
end Brent.Formal.FiniteLocalizationComparison
