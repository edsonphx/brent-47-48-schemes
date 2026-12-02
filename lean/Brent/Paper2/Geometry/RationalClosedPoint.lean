import Brent.AffineGerm
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! Dimension at a rational closed point of an affine integral
variety. No regularity of that point is required. Noether
normalization and going down give the lower bound at the specified
maximal ideal; incomparability gives the global upper bound. -/
namespace Brent.Paper2.Geometry.RationalClosedPoint
open MvPolynomial

section PolynomialPoint
variable (k : Type*) [Field k] (n : Nat)

noncomputable def specializeFirst (a : Fin n → k) (j : Nat) :
    MvPolynomial (Fin n) k →+* MvPolynomial (Fin n) k :=
  eval₂Hom C (fun i => if i.val < j then C (a i) else X i)

theorem specializeFirst_comp (a : Fin n → k) (j : Nat) :
    (specializeFirst k n a (j+1)).comp (specializeFirst k n a j) =
      specializeFirst k n a (j+1) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [specializeFirst]
  · intro i
    by_cases hi : i.val < j
    · simp [specializeFirst,hi,show i.val < j+1 by omega,
        show ¬ j < i.val by omega]
    · simp [specializeFirst,hi]

theorem specializeFirst_all (a : Fin n → k) :
    specializeFirst k n a n = C.comp (eval a) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [specializeFirst]
  · intro i; simp [specializeFirst,i.isLt]

theorem step_strict (a : Fin n → k) (j : Fin n) :
    RingHom.ker (specializeFirst k n a j.val) <
      RingHom.ker (specializeFirst k n a (j.val+1)) := by
  apply lt_of_le_of_ne
  · intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    rw [← specializeFirst_comp, RingHom.comp_apply, hp, map_zero]
  · intro he
    have hmem : X j-C (a j) ∈ RingHom.ker (specializeFirst k n a (j.val+1)) := by
      simp [RingHom.mem_ker,specializeFirst]
    rw [← he,RingHom.mem_ker] at hmem
    have hzero : (X j-C (a j) : MvPolynomial (Fin n) k)=0 := by
      simpa [specializeFirst] using hmem
    have hh := congrArg (coeff (Finsupp.single j 1)) hzero
    have hne : (0 : Fin n →₀ Nat) ≠ Finsupp.single j 1 :=
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    simpa [coeff_X,coeff_C,hne] using hh

noncomputable def chain (a : Fin n → k) : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) k)) :=
  LTSeries.mk n
    (fun j => ⟨RingHom.ker (specializeFirst k n a j.val),RingHom.ker_isPrime _⟩)
    (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      exact step_strict k n a j)

theorem chain_last (a : Fin n → k) :
    (chain k n a).last.asIdeal = RingHom.ker (eval a) := by
  change RingHom.ker (specializeFirst k n a n)=_
  rw [specializeFirst_all]
  ext p
  simp [RingHom.mem_ker,C_eq_zero]

theorem height_eval (a : Fin n → k) :
    (n : ℕ∞) ≤ (RingHom.ker (eval a)).height := by
  letI : (RingHom.ker (eval a)).IsPrime := RingHom.ker_isPrime _
  have hh := Order.length_le_height_last (p := chain k n a)
  change (n : ℕ∞) ≤ Order.height (chain k n a).last at hh
  rw [Ideal.height_eq_primeHeight]
  change (n : ℕ∞) ≤ Order.height
    (⟨RingHom.ker (eval a),RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (MvPolynomial (Fin n) k))
  have he : (chain k n a).last =
      (⟨RingHom.ker (eval a),RingHom.ker_isPrime _⟩ :
        PrimeSpectrum (MvPolynomial (Fin n) k)) :=
    PrimeSpectrum.ext (chain_last k n a)
  rwa [he] at hh

end PolynomialPoint

section AffineDomain
variable {k A : Type*} [Field k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A]

local instance (ρ : A →ₐ[k] k) : (RingHom.ker ρ.toRingHom).IsPrime :=
  RingHom.ker_isPrime _

/-- Every rational closed point of an affine domain has the global
Krull dimension, even when its local ring is singular. -/
theorem local_eq_global (ρ : A →ₐ[k] k) :
    ringKrullDim (Localization.AtPrime (RingHom.ker ρ.toRingHom)) =
      ringKrullDim A := by
  classical
  obtain ⟨n,g,hg,hint⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let f : P →+* A := g.toRingHom
  letI : Algebra P A := f.toAlgebra
  letI : Algebra.IsIntegral P A := ⟨hint⟩
  letI : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hg
  letI : GCDMonoid P := UniqueFactorizationMonoid.toGCDMonoid P
  letI : IsIntegrallyClosed P := inferInstance
  letI : Algebra.HasGoingDown P A := inferInstance
  let Q : Ideal A := RingHom.ker ρ.toRingHom
  letI : Q.IsPrime := RingHom.ker_isPrime _
  let a : Fin n → k := fun i => ρ (g (X i))
  have hcomp : ρ.toRingHom.comp f = eval a := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ρ (g (C c))=eval a (C c)
      rw [eval_C]
      change ρ (g (algebraMap k P c))=c
      rw [g.commutes]
      simpa using ρ.commutes c
    · intro i
      simp [a,f]
  have hQ : Q.under P = RingHom.ker (eval a) := by
    change Ideal.comap f (RingHom.ker ρ.toRingHom)=_
    ext p
    change ρ (f p)=0 ↔ eval a p=0
    rw [← hcomp]
    rfl
  let L := chain k n a
  haveI : Q.LiesOver L.last.asIdeal := ⟨(chain_last k n a).trans hQ.symm⟩
  obtain ⟨M,hM,hlast,_⟩ := Ideal.exists_ltSeries_of_hasGoingDown L Q
  have hheight : (n : ℕ∞) ≤ Q.height := by
    have h := Order.length_le_height_last (p := M)
    rw [hM,hlast] at h
    rw [Ideal.height_eq_primeHeight]
    exact h
  have hupper : ringKrullDim A ≤ ringKrullDim P := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
    intro x y hxy
    obtain ⟨hle,z,hzy,hzx⟩ := SetLike.lt_iff_le_and_exists.mp
      (show x.asIdeal < y.asIdeal from hxy)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hzy,hzx⟩
      (Algebra.IsIntegral.isIntegral z)
  have hP : ringKrullDim P = n := by
    simp [P,MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
  rw [hP] at hupper
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker ρ.toRingHom)
    (Localization.AtPrime (RingHom.ker ρ.toRingHom))]
  change (Q.height : WithBot ℕ∞) = ringKrullDim A
  apply le_antisymm
  · exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  · exact hupper.trans (by exact_mod_cast hheight)

end AffineDomain
end Brent.Paper2.Geometry.RationalClosedPoint
