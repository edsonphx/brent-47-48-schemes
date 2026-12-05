import Brent.Paper2.RestrictedOrbits.RankToIsolation
import Brent.Paper2.Generix.Publication

/-! Restricted-orbit portion of publication item 45.

The original ordered 48-term point on each stored D(2) curve is
restricted to a different twelve-term support. The exceptional
polynomials, nonzero pivots, and characteristic-zero rank transfer
are GENERIX's source-bound declarations. The orbit is the actual
product-one scaling torus, and openness is the explicit isomorphism
of its coordinate ring with an open of the unreduced Brent scheme.
No characteristic-zero field is required to be algebraically closed.
-/
namespace Brent.Paper2.RestrictedOrbits
open Brent Brent.Paper2.Early.Helios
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
  point (Generix.chart j) a

def sequentialPivots (i j : Fin 4) (a : K)
    (ha : Generix.GoodParameter i j a) :
    Pivots (sequentialPoint j a) (Dimetrix.support i) where
  u s := Generix.pivotEntry j 0 s.val
  v s := Generix.pivotEntry j 1 s.val
  u_ne s := div_ne_zero ((Generix.good_components i j a ha).2.2 s.val 0)
    (Generix.good_components i j a ha).1
  v_ne s := div_ne_zero ((Generix.good_components i j a ha).2.2 s.val 1)
    (Generix.good_components i j a ha).1

theorem sequential_solves (i j : Fin 4) (a : K)
    (ha : Generix.GoodParameter i j a) : (sequentialPoint j a).Solves :=
  Generix.chart_solves j a (Generix.good_components i j a ha).1

theorem sequential_rank (i j : Fin 4) (a : K)
    (ha : Generix.GoodParameter i j a) :
    552 ≤ (Dimetrix.restrictedJacobian
      (Dimetrix.restrict i (sequentialPoint j a))).rank := by
  exact Generix.generic_rank_ge i j a ha

theorem restricted_torus_has_24_parameters (i : Fin 4) :
    Fintype.card (TorusVar (Dimetrix.support i)) = 24 := by
  rw [torus_variable_count,← Dimetrix.active_image,
    Finset.card_image_of_injective _ (Dimetrix.active_injective i)]
  simp

/-- Scheme-theoretic local openness at every good sequential parameter.
The hypotheses refer to the explicit source-bound exceptional
polynomial, not a sampled rank assertion or an assumed orbit dimension. -/
theorem sequential_orbit_open (i j : Fin 4) (a : K)
    (ha : Generix.GoodParameter i j a) :
    RestrictedOrbitOpen (sequentialPoint j a) (Dimetrix.support i) := by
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
        RestrictedOrbitOpen (sequentialPoint j a) (Dimetrix.support i) := by
  refine ⟨Generix.genericPolynomial i j,Generix.generic_at_one i j hij,?_,?_⟩
  · simpa [Generix.GoodParameter] using (Generix.exceptional_finite (K:=K) i j hij)
  · intro a ha
    exact sequential_orbit_open i j a ha

theorem common_good_of_eval (a : K)
    (ha : (Generix.commonPolynomial (K:=K)).eval a ≠ 0)
    (i j : Fin 4) (hij : i ≠ j) : Generix.GoodParameter i j a := by
  rw [Generix.eval_commonPolynomial] at ha
  have hi := Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ i)
  have hj := Finset.prod_ne_zero_iff.mp hi j (Finset.mem_univ j)
  simpa [Generix.GoodParameter,hij] using hj

/-- The manuscript's twelve generic assertions on one explicit common
nonempty parameter-open. At h=1 the common polynomial is nonzero.
The exact restricted rank, local dimension and regularity are retained,
alongside the strictly stronger scheme-level orbit assertion. -/
theorem common_sequential_orbits_open [CharZero K] :
    ∃ P : Polynomial K, P.eval 1 ≠ 0 ∧
      ∀ a : K, P.eval a ≠ 0 → ∀ i j : Fin 4, i ≠ j →
        (sequentialPoint j a).Solves ∧
        (Dimetrix.restrictedJacobian
          (Dimetrix.restrict i (sequentialPoint j a))).rank = 552 ∧
        ringKrullDim (Dimetrix.RestrictedLocalRing
          (Dimetrix.restrict i (sequentialPoint j a))) = 24 ∧
        IsRegularLocalRing (Dimetrix.RestrictedLocalRing
          (Dimetrix.restrict i (sequentialPoint j a))) ∧
        RestrictedOrbitOpen (sequentialPoint j a) (Dimetrix.support i) := by
  refine ⟨Generix.commonPolynomial,Generix.common_at_one,?_⟩
  intro a ha i j hij
  have hg := common_good_of_eval a ha i j hij
  obtain ⟨hs,hr,hd,hreg⟩ := Generix.generic_exact i j a hg
  exact ⟨hs,hr,hd,hreg,sequential_orbit_open i j a hg⟩

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.restricted_torus_has_24_parameters
#print axioms Brent.Paper2.RestrictedOrbits.sequential_orbit_open
#print axioms Brent.Paper2.RestrictedOrbits.sequential_generic_orbit_open
#print axioms Brent.Paper2.RestrictedOrbits.common_sequential_orbits_open
