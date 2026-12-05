import Brent.Paper2.RestrictedOrbits.RankToIsolation
import Brent.Paper2.GenericRestricted.Publication

/-! Restricted-orbit portion of publication item 45.

The original ordered 48-term point on each stored D(2) curve is
restricted to a different twelve-term support. The exceptional
polynomials, nonzero pivots, and characteristic-zero rank transfer
are GENERIC_RESTRICTED's source-bound declarations. The orbit is the actual
product-one scaling torus, and openness is the explicit isomorphism
of its coordinate ring with an open of the unreduced Brent scheme.
No characteristic-zero field is required to be algebraically closed.
-/
namespace Brent.Paper2.RestrictedOrbits
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

/-- This is an affine coordinate-ring certificate of an open immersion,
compatible with the actual orbit morphism from the finite-type torus.
Both principal localizations are taken in the original fixed-external
factor quotient; the marked point survives them. -/
def RestrictedOrbitOpen (q : Table K) (S : Finset Term) : Prop :=
  ∃ (p : Pivots q S) (hq : q.Solves)
    (t : Slice p) (ht : mark q (sliceFixed p) hq t ≠ 0)
    (e : OrbitOpenRing p t ≃+* TorusRing K S),
    (e.toRingHom.comp (openBase p t)).comp (pivotBase p) = orbitHom p hq

def sequentialPoint (j : Fin 4) (a : K) : Table K :=
  point (GenericRestricted.chart j) a

def sequentialPivots (i j : Fin 4) (a : K)
    (ha : GenericRestricted.GoodParameter i j a) :
    Pivots (sequentialPoint j a) (RestrictedDimensions.support i) where
  u s := GenericRestricted.pivotEntry j 0 s.val
  v s := GenericRestricted.pivotEntry j 1 s.val
  u_ne s := div_ne_zero ((GenericRestricted.good_components i j a ha).2.2 s.val 0)
    (GenericRestricted.good_components i j a ha).1
  v_ne s := div_ne_zero ((GenericRestricted.good_components i j a ha).2.2 s.val 1)
    (GenericRestricted.good_components i j a ha).1

theorem sequential_solves (i j : Fin 4) (a : K)
    (ha : GenericRestricted.GoodParameter i j a) : (sequentialPoint j a).Solves :=
  GenericRestricted.chart_solves j a (GenericRestricted.good_components i j a ha).1

theorem sequential_rank (i j : Fin 4) (a : K)
    (ha : GenericRestricted.GoodParameter i j a) :
    552 ≤ (RestrictedDimensions.restrictedJacobian
      (RestrictedDimensions.restrict i (sequentialPoint j a))).rank := by
  exact GenericRestricted.generic_rank_ge i j a ha

theorem restricted_torus_has_24_parameters (i : Fin 4) :
    Fintype.card (TorusVar (RestrictedDimensions.support i)) = 24 := by
  rw [torus_variable_count,← RestrictedDimensions.active_image,
    Finset.card_image_of_injective _ (RestrictedDimensions.active_injective i)]
  simp

/-- Scheme-theoretic local openness at every good sequential parameter.
The hypotheses refer to the explicit source-bound exceptional
polynomial, not a sampled rank assertion or an assumed orbit dimension. -/
theorem sequential_orbit_open (i j : Fin 4) (a : K)
    (ha : GenericRestricted.GoodParameter i j a) :
    RestrictedOrbitOpen (sequentialPoint j a) (RestrictedDimensions.support i) := by
  let p := sequentialPivots i j a ha
  let hq := sequential_solves i j a ha
  obtain ⟨t,ht,e,he⟩ := restricted_orbit_open_of_rank i p hq
    (sequential_rank i j a ha)
  exact ⟨p,hq,t,ht,e,he⟩

/-- Each of the twelve ordered off-diagonal configurations has a
nonempty explicit principal parameter-open, with a finite exceptional
set, on which the original restricted orbit is an open subscheme.
All coefficients and geometric hypotheses are supplied by the actual
source-bound proofs. -/
theorem sequential_generic_orbit_open [CharZero K]
    (i j : Fin 4) (hij : i ≠ j) :
    ∃ P : Polynomial K, P.eval 1 ≠ 0 ∧
      {a : K | P.eval a = 0}.Finite ∧
      ∀ a : K, P.eval a ≠ 0 →
        RestrictedOrbitOpen (sequentialPoint j a) (RestrictedDimensions.support i) := by
  refine ⟨GenericRestricted.genericPolynomial i j,GenericRestricted.generic_at_one i j hij,?_,?_⟩
  · simpa [GenericRestricted.GoodParameter] using (GenericRestricted.exceptional_finite (K:=K) i j hij)
  · intro a ha
    exact sequential_orbit_open i j a ha

theorem common_good_of_eval (a : K)
    (ha : (GenericRestricted.commonPolynomial (K:=K)).eval a ≠ 0)
    (i j : Fin 4) (hij : i ≠ j) : GenericRestricted.GoodParameter i j a := by
  rw [GenericRestricted.eval_commonPolynomial] at ha
  have hi := Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ i)
  have hj := Finset.prod_ne_zero_iff.mp hi j (Finset.mem_univ j)
  simpa [GenericRestricted.GoodParameter,hij] using hj

/-- The manuscript's twelve generic assertions on one explicit common
nonempty parameter-open. At h=1 the common polynomial is nonzero.
The exact restricted rank, local dimension and regularity are retained,
alongside the strictly stronger scheme-level orbit assertion. -/
theorem common_sequential_orbits_open [CharZero K] :
    ∃ P : Polynomial K, P.eval 1 ≠ 0 ∧
      ∀ a : K, P.eval a ≠ 0 → ∀ i j : Fin 4, i ≠ j →
        (sequentialPoint j a).Solves ∧
        (RestrictedDimensions.restrictedJacobian
          (RestrictedDimensions.restrict i (sequentialPoint j a))).rank = 552 ∧
        ringKrullDim (RestrictedDimensions.RestrictedLocalRing
          (RestrictedDimensions.restrict i (sequentialPoint j a))) = 24 ∧
        IsRegularLocalRing (RestrictedDimensions.RestrictedLocalRing
          (RestrictedDimensions.restrict i (sequentialPoint j a))) ∧
        RestrictedOrbitOpen (sequentialPoint j a) (RestrictedDimensions.support i) := by
  refine ⟨GenericRestricted.commonPolynomial,GenericRestricted.common_at_one,?_⟩
  intro a ha i j hij
  have hg := common_good_of_eval a ha i j hij
  obtain ⟨hs,hr,hd,hreg⟩ := GenericRestricted.generic_exact i j a hg
  exact ⟨hs,hr,hd,hreg,sequential_orbit_open i j a hg⟩

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.restricted_torus_has_24_parameters
#print axioms Brent.Paper2.RestrictedOrbits.sequential_orbit_open
#print axioms Brent.Paper2.RestrictedOrbits.sequential_generic_orbit_open
#print axioms Brent.Paper2.RestrictedOrbits.common_sequential_orbits_open
