import Brent.Paper2.IntegralLocalCompletion
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Actual marked-local finite quotients for DPS48

This module moves the centered polynomial Brent presentation through the
actual localization at the marked prime.  The finite quotients retain the
full centered equation ideal.  The comparison with the formal-series
quotients is made by polynomial truncation, not by a tangent approximation.

The local ring below is written in translated coordinates.  The translation
is the polynomial substitution already defined in IntegralLocalCompletion;
it is an automorphism, so this is the original marked local ring in a
different polynomial coordinate system.
-/

namespace Brent.Paper2.IntegralLocalCompletionBridge

open Brent.Paper2.IntegralLocalCompletion
open Brent.Paper2.Formal
open Brent.Formal
open Brent.Formal.MixedAdicCompleteness
open Brent.Formal.TruncatedPolynomialComparison
open MvPowerSeries IsLocalRing

noncomputable section

local instance fact_three_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

abbrev P := IntegralPolynomial
abbrev S := IntegralSeries
abbrev E : Ideal P := centeredPolynomialIdeal Integral.dpsR0

local instance markIdeal_isMaximal_inst : markIdeal.IsMaximal :=
  markIdeal_isMaximal

/-- Translation by the stored integral point, with inverse translation. -/
def centeredPolynomialEvalInv (q : Decomposition Integral.R0 Vertex Term48) :
    P →+* P :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : Integral.R0 →+* P)
    (fun x => MvPolynomial.X x - MvPolynomial.C (q.coordinates x))

theorem centeredPolynomialEval_left_inv
    (q : Decomposition Integral.R0 Vertex Term48) :
    (centeredPolynomialEvalInv q).comp (centeredPolynomialEval q) =
      RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [centeredPolynomialEvalInv, centeredPolynomialEval]
  · intro x
    simp [centeredPolynomialEvalInv, centeredPolynomialEval]

theorem centeredPolynomialEval_right_inv
    (q : Decomposition Integral.R0 Vertex Term48) :
    (centeredPolynomialEval q).comp (centeredPolynomialEvalInv q) =
      RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [centeredPolynomialEvalInv, centeredPolynomialEval]
  · intro x
    simp [centeredPolynomialEvalInv, centeredPolynomialEval]

/-- The centered polynomial substitution is an actual polynomial-ring
automorphism, not just a formal-series coordinate change. -/
noncomputable def centeredPolynomialEquiv
    (q : Decomposition Integral.R0 Vertex Term48) : P ≃+* P :=
  RingEquiv.ofBijective (centeredPolynomialEval q) (by
    constructor
    · intro a b hab
      have ha := congrArg (fun f : P →+* P => f a)
        (centeredPolynomialEval_left_inv q)
      have hb := congrArg (fun f : P →+* P => f b)
        (centeredPolynomialEval_left_inv q)
      simp only [RingHom.comp_apply, RingHom.id_apply] at ha hb
      calc
        a = centeredPolynomialEvalInv q (centeredPolynomialEval q a) := ha.symm
        _ = centeredPolynomialEvalInv q (centeredPolynomialEval q b) :=
          congrArg (centeredPolynomialEvalInv q) hab
        _ = b := hb
    · intro p
      refine ⟨centeredPolynomialEvalInv q p, ?_⟩
      have hp := congrArg (fun f : P →+* P => f p)
        (centeredPolynomialEval_right_inv q)
      simpa only [RingHom.comp_apply, RingHom.id_apply] using hp)

/-- The original marked point ideal before translating the polynomial
coordinates. -/
def originalMarkIdeal (q : Decomposition Integral.R0 Vertex Term48) : Ideal P :=
  RingHom.ker (markPolynomial.comp (centeredPolynomialEval q))

theorem originalMarkIdeal_eq_comap
    (q : Decomposition Integral.R0 Vertex Term48) :
    originalMarkIdeal q = Ideal.comap (centeredPolynomialEval q) markIdeal := by
  rfl

theorem centeredPolynomialIdeal_eq_map_brentIdeal :
    E = (Brent.brentIdeal Integral.R0 Vertex Term48).map
      (centeredPolynomialEval Integral.dpsR0) := by
  rw [E, centeredPolynomialIdeal, Brent.brentIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

theorem centeredPolynomialEquiv_map_originalMarkIdeal :
    (originalMarkIdeal Integral.dpsR0).map
      (centeredPolynomialEquiv Integral.dpsR0).toRingHom = markIdeal := by
  rw [originalMarkIdeal_eq_comap]
  exact Ideal.map_comap_of_surjective _ (centeredPolynomialEquiv Integral.dpsR0).surjective

/-- The original ordered Brent coordinate ring, before translating the
stored integral point to the origin. -/
abbrev OriginalCoordinateRing :=
  Brent.CoordinateRing Integral.R0 Vertex Term48

/-- The quotient of the centered polynomial chart by the actual centered
Brent equations. -/
abbrev CenteredCoordinateRing := P ⧸ E

def centeredPolynomialMap : P →+* CenteredCoordinateRing :=
  (Ideal.Quotient.mk E).comp
    (centeredPolynomialEquiv Integral.dpsR0).toRingHom

theorem centeredPolynomialMap_kernel :
    RingHom.ker centeredPolynomialMap =
      Brent.brentIdeal Integral.R0 Vertex Term48 := by
  rw [centeredPolynomialMap, ← RingHom.comap_ker, Ideal.mk_ker,
    ← centeredPolynomialIdeal_eq_map_brentIdeal]
  exact Ideal.comap_map_of_surjective' _
    (centeredPolynomialEquiv Integral.dpsR0).surjective

theorem centeredPolynomialMap_surjective :
    Function.Surjective centeredPolynomialMap :=
  Ideal.Quotient.mk_surjective.comp
    (centeredPolynomialEquiv Integral.dpsR0).surjective

/-- Translation identifies the original Brent coordinate ring with the
centered polynomial quotient, retaining every original equation. -/
noncomputable def centeredCoordinateEquiv :
    OriginalCoordinateRing ≃+* CenteredCoordinateRing :=
  (Ideal.quotEquivOfEq (centeredPolynomialMap_kernel).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f:=centeredPolynomialMap) centeredPolynomialMap_surjective)

@[simp] theorem centeredCoordinateEquiv_mk (p : P) :
    centeredCoordinateEquiv (Ideal.Quotient.mk
      (Brent.brentIdeal Integral.R0 Vertex Term48) p) =
        Ideal.Quotient.mk E (centeredPolynomialEquiv Integral.dpsR0 p) := by
  simp [centeredCoordinateEquiv, centeredPolynomialMap,
    centeredPolynomialEquiv, centeredPolynomialEval]

/-- Evaluation at the original DPS48 point followed by reduction modulo
three, expressed before translating the polynomial variables. -/
def originalPointMap : OriginalCoordinateRing →+* ZMod 3 :=
  Ideal.Quotient.lift (Brent.brentIdeal Integral.R0 Vertex Term48)
    (markPolynomial.comp (centeredPolynomialEval Integral.dpsR0))
    (by
      rw [← Ideal.map_le_iff_le_comap,
        centeredPolynomialIdeal_eq_map_brentIdeal]
      exact centeredPolynomialIdeal_le_markIdeal Integral.dpsR0_solves)

theorem originalPointMap_surjective :
    Function.Surjective originalPointMap := by
  intro z
  obtain ⟨p, hp⟩ := markPolynomial_surjective z
  obtain ⟨q, hq⟩ := (centeredPolynomialEquiv Integral.dpsR0).surjective p
  refine ⟨Ideal.Quotient.mk _ q, ?_⟩
  change markPolynomial (centeredPolynomialEval Integral.dpsR0 q) = z
  rw [← hq]
  exact hp

def originalPointIdeal : Ideal OriginalCoordinateRing :=
  RingHom.ker originalPointMap

theorem originalPointIdeal_isMaximal : originalPointIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective originalPointMap originalPointMap_surjective

/-- The ambient polynomial local ring at the translated DPS48 mark. -/
abbrev AmbientLocal := Localization.AtPrime markIdeal

/-- The centered Brent equations in the ambient marked localization. -/
def localizedEquations : Ideal AmbientLocal :=
  E.map (algebraMap P AmbientLocal)

/-- The actual marked local ring, expressed in the centered polynomial chart. -/
abbrev CenteredMarkedLocal := AmbientLocal ⧸ localizedEquations

def localQuotient : AmbientLocal →+* CenteredMarkedLocal :=
  Ideal.Quotient.mk localizedEquations

theorem localizedEquations_le_maximal :
    localizedEquations ≤ maximalIdeal AmbientLocal := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono
    (centeredPolynomialIdeal_le_markIdeal Integral.dpsR0_solves)

theorem localizedEquations_ne_top : localizedEquations ≠ ⊤ := by
  intro h
  have htop : maximalIdeal AmbientLocal = ⊤ :=
    top_le_iff.mp (h ▸ localizedEquations_le_maximal)
  exact (maximalIdeal.isMaximal AmbientLocal).ne_top htop

instance centeredMarkedLocal_nontrivial : Nontrivial CenteredMarkedLocal :=
  Ideal.Quotient.nontrivial_iff.mpr localizedEquations_ne_top

instance centeredMarkedLocal_isLocalRing : IsLocalRing CenteredMarkedLocal :=
  IsLocalRing.of_surjective' localQuotient Ideal.Quotient.mk_surjective

theorem centeredMarkedLocal_maximalIdeal :
    maximalIdeal CenteredMarkedLocal =
      (maximalIdeal AmbientLocal).map localQuotient := by
  letI : IsLocalHom localQuotient :=
    IsLocalHom.of_surjective localQuotient Ideal.Quotient.mk_surjective
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ maximalIdeal AmbientLocal := by
      rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
      intro hy
      exact hx (hy.map localQuotient)
    exact Ideal.mem_map_of_mem localQuotient hy
  · exact IsLocalRing.map_maximalIdeal_le localQuotient

theorem markIdeal_map_centeredMarkedLocal :
    markIdeal.map (algebraMap P CenteredMarkedLocal) =
      maximalIdeal CenteredMarkedLocal := by
  calc
    markIdeal.map (algebraMap P CenteredMarkedLocal) =
        (markIdeal.map (algebraMap P AmbientLocal)).map localQuotient := by
          rw [Ideal.map_map]
          rfl
    _ = (maximalIdeal AmbientLocal).map localQuotient := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
    _ = maximalIdeal CenteredMarkedLocal :=
          centeredMarkedLocal_maximalIdeal.symm

/-- The coefficient and variable ideals in the centered polynomial ring. -/
def polynomialCoefficientIdeal : Ideal P :=
  Ideal.span {MvPolynomial.C (3 : Integral.R0)}

def polynomialVariableIdeal : Ideal P :=
  MvPolynomial.idealOfVars IntegralVariables Integral.R0

/-- The rectangular mixed-adic filtration in the centered polynomial ring. -/
def polynomialRectangle (n : Nat) : Ideal P :=
  polynomialCoefficientIdeal ^ n ⊔ polynomialVariableIdeal ^ n

def actualLevel (n : Nat) : Ideal CenteredMarkedLocal :=
  (polynomialRectangle n).map (algebraMap P CenteredMarkedLocal)

def actualFiltration :
    CofinalFiltration (maximalIdeal CenteredMarkedLocal) where
  level := actualLevel
  decreasing := by
    intro m n h
    apply Ideal.map_mono
    exact sup_le_sup (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)
  lower n := by
    rw [markIdeal_map_centeredMarkedLocal, ← Ideal.map_pow]
    apply Ideal.map_mono
    rw [markIdeal_eq]
    have h :
        (polynomialVariableIdeal ⊔ polynomialCoefficientIdeal) ^ (n+n) ≤
          polynomialVariableIdeal ^ n ⊔ polynomialCoefficientIdeal ^ n :=
      Ideal.sup_pow_add_le_pow_sup_pow
    simpa [polynomialRectangle, polynomialVariableIdeal,
      polynomialCoefficientIdeal, sup_comm] using h
  upper n := by
    rw [markIdeal_map_centeredMarkedLocal, ← Ideal.map_pow]
    apply Ideal.map_mono
    rw [markIdeal_eq]
    unfold polynomialRectangle polynomialVariableIdeal polynomialCoefficientIdeal
    exact sup_le
      (Ideal.pow_right_mono le_sup_right n)
      (Ideal.pow_right_mono le_sup_left n)

/-- The centered equation ideal is contained in the maximal ideal of the
formal series ring, since every centered Brent equation has zero constant
coefficient. -/
theorem centeredEquation_le_seriesMaximal :
    idealAt Integral.dpsR0 ≤ maximalIdeal S := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e, rfl⟩
  rw [IsLocalRing.mem_maximalIdeal]
  change ¬ IsUnit (eqAt Integral.dpsR0 e)
  rw [MvPowerSeries.isUnit_iff_constantCoeff,
    constantCoeff_eqAt Integral.dpsR0_solves e]
  simp

theorem centeredEquation_ne_top : idealAt Integral.dpsR0 ≠ ⊤ := by
  apply ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top
  exact centeredEquation_le_seriesMaximal

instance formalLocal_nontrivial : Nontrivial (AhatAt Integral.dpsR0) :=
  Ideal.Quotient.nontrivial_iff.mpr centeredEquation_ne_top

instance formalLocal_isLocalRing : IsLocalRing (AhatAt Integral.dpsR0) :=
  IsLocalRing.of_surjective'
    (Ideal.Quotient.mk (idealAt Integral.dpsR0))
    Ideal.Quotient.mk_surjective

theorem formalLocal_maximalIdeal :
    maximalIdeal (AhatAt Integral.dpsR0) =
      (maximalIdeal S).map (Ideal.Quotient.mk (idealAt Integral.dpsR0)) := by
  let f : S →+* AhatAt Integral.dpsR0 :=
    Ideal.Quotient.mk (idealAt Integral.dpsR0)
  letI : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
      intro hy
      exact hx (hy.map f)
    exact Ideal.mem_map_of_mem f hy
  · exact IsLocalRing.map_maximalIdeal_le f

def formalLevel (n : Nat) : Ideal (AhatAt Integral.dpsR0) :=
  (rectangle (σ:=IntegralVariables) (3 : Integral.R0) n).map
    (Ideal.Quotient.mk (idealAt Integral.dpsR0))

def formalFiltration :
    CofinalFiltration (maximalIdeal (AhatAt Integral.dpsR0)) where
  level := formalLevel
  decreasing := by
    intro m n h
    apply Ideal.map_mono
    exact sup_le_sup (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)
  lower n := by
    rw [formalLocal_maximalIdeal, ← Ideal.map_pow,
      MixedAdicCompleteness.maximalIdeal_eq (σ:=IntegralVariables)
        (3 : Integral.R0) (MixedAdicCoefficientComparison.local_maximal 3)]
    apply Ideal.map_mono
    exact mixed_to_rectangle (σ:=IntegralVariables) (3 : Integral.R0) n
  upper n := by
    rw [formalLocal_maximalIdeal, ← Ideal.map_pow,
      MixedAdicCompleteness.maximalIdeal_eq (σ:=IntegralVariables)
        (3 : Integral.R0) (MixedAdicCoefficientComparison.local_maximal 3)]
    apply Ideal.map_mono
    exact rectangle_to_mixed (σ:=IntegralVariables) (3 : Integral.R0) n

theorem mark_pow_le_polynomialRectangle (n : Nat) :
    markIdeal ^ (n+n) ≤ E ⊔ polynomialRectangle n := by
  have h :
      (polynomialVariableIdeal ⊔ polynomialCoefficientIdeal) ^ (n+n) ≤
        polynomialVariableIdeal ^ n ⊔ polynomialCoefficientIdeal ^ n :=
    Ideal.sup_pow_add_le_pow_sup_pow
  rw [markIdeal_eq]
  have h' : markIdeal ^ (n+n) ≤ polynomialRectangle n := by
    simpa [polynomialRectangle, polynomialVariableIdeal,
      polynomialCoefficientIdeal, sup_comm] using h
  exact h'.trans le_sup_right

theorem polynomialRectangle_antitone {m n : Nat} (h : m ≤ n) :
    polynomialRectangle n ≤ polynomialRectangle m :=
  sup_le_sup (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)

def localizedRectangle (n : Nat) : Ideal AmbientLocal :=
  (polynomialRectangle n).map (algebraMap P AmbientLocal)

theorem actualLevel_eq (n : Nat) :
    actualLevel n = (localizedRectangle n).map localQuotient := by
  simp [actualLevel, localizedRectangle, localQuotient,
    Ideal.map_map, CenteredMarkedLocal]

theorem localizedSum_eq (n : Nat) :
    localizedEquations ⊔ localizedRectangle n =
      (E ⊔ polynomialRectangle n).map (algebraMap P AmbientLocal) := by
  rw [localizedEquations, localizedRectangle, Ideal.map_sup]

/-- The exact finite quotient of the translated marked local ring. -/
def finiteComparison (n : Nat) :
    (CenteredMarkedLocal ⧸ actualLevel n) ≃+*
      (AhatAt Integral.dpsR0 ⧸ formalLevel n) := by
  let J : Ideal P := E ⊔ polynomialCoefficientIdeal ^ n
  let Rn : Ideal P := polynomialRectangle n
  have hpoly :
      TruncatedPolynomialComparison.polynomialIdeal J n = E ⊔ Rn := by
    simp [TruncatedPolynomialComparison.polynomialIdeal, J, Rn,
      polynomialRectangle, polynomialVariableIdeal,
      polynomialCoefficientIdeal, sup_assoc]
  have hseries :
      TruncatedPolynomialComparison.seriesIdeal J n =
        idealAt Integral.dpsR0 ⊔
          rectangle (σ:=IntegralVariables) (3 : Integral.R0) n := by
    have hc :
        polynomialCoefficientIdeal.map polyToSeries =
          MixedAdicCompleteness.coefficientIdeal (σ:=IntegralVariables) (3 : Integral.R0) := by
      rw [polynomialCoefficientIdeal,
        MixedAdicCompleteness.coefficientIdeal, Ideal.map_span,
        Set.image_singleton]
      simp [polyToSeries]
    have hJ :
        J.map polyToSeries =
          idealAt Integral.dpsR0 ⊔
            (MixedAdicCompleteness.coefficientIdeal
              (σ:=IntegralVariables) (3 : Integral.R0)) ^ n := by
      rw [J, Ideal.map_sup, centeredPolynomialIdeal_map,
        Ideal.map_pow, hc]
    rw [TruncatedPolynomialComparison.seriesIdeal, hJ,
      MixedAdicCompleteness.rectangle]
    exact sup_assoc _ _ _
  have hpow : markIdeal ^ (n+n) ≤ E ⊔ Rn :=
    mark_pow_le_polynomialRectangle n
  let e0 :
      (CenteredMarkedLocal ⧸ actualLevel n) ≃+*
        (AmbientLocal ⧸ (localizedEquations ⊔ localizedRectangle n)) :=
    (Ideal.quotEquivOfEq (actualLevel_eq n)).trans
      (Ideal.quotQuotEquivQuotSup localizedEquations (localizedRectangle n))
  let e1 :
      (AmbientLocal ⧸ (localizedEquations ⊔ localizedRectangle n)) ≃+*
        (P ⧸ (E ⊔ Rn)) :=
    (Ideal.quotEquivOfEq (localizedSum_eq n)).trans
      (FiniteLocalizationComparison.quotientEquiv markIdeal (E ⊔ Rn) hpow)
  let e2 :
      (P ⧸ (E ⊔ Rn)) ≃+*
        (S ⧸ (idealAt Integral.dpsR0 ⊔
          rectangle (σ:=IntegralVariables) (3 : Integral.R0) n)) :=
    (Ideal.quotEquivOfEq hpoly.symm).trans
      ((TruncatedPolynomialComparison.finiteEquiv J n).symm.trans
        (Ideal.quotEquivOfEq hseries))
  let e3 :
      (S ⧸ (idealAt Integral.dpsR0 ⊔
        rectangle (σ:=IntegralVariables) (3 : Integral.R0) n)) ≃+*
        (AhatAt Integral.dpsR0 ⧸ formalLevel n) :=
    (Ideal.quotQuotEquivQuotSup (idealAt Integral.dpsR0)
      (rectangle (σ:=IntegralVariables) (3 : Integral.R0) n)).symm
  exact e0.trans (e1.trans (e2.trans e3))


/-- The inverse of the finite polynomial-to-series comparison sends a
polynomial class to its actual series class.  Truncation changes the
polynomial only by the prescribed variable-power ideal. -/
theorem truncatedFiniteEquiv_symm_mk
    (J : Ideal P) (n : Nat) (p : P) :
    (TruncatedPolynomialComparison.finiteEquiv J n).symm
      (Ideal.Quotient.mk _ p) =
        Ideal.Quotient.mk _ (polyToSeries p) := by
  have hagree := TruncatedPolynomialComparison.agrees J n
    (polyToSeries p) p (by simp [polyToSeries])
  apply (TruncatedPolynomialComparison.finiteEquiv J n).injective
  rw [RingEquiv.apply_symm_apply,
    TruncatedPolynomialComparison.finiteEquiv_mk]
  exact hagree

@[simp] theorem finiteComparison_algebraMap (n : Nat) (p : P) :
    finiteComparison n
      (Ideal.Quotient.mk (actualLevel n) (algebraMap P CenteredMarkedLocal p)) =
    Ideal.Quotient.mk (formalLevel n)
      (Ideal.Quotient.mk E (polyToSeries p)) := by
  simp [finiteComparison, actualLevel, formalLevel, localizedRectangle,
    localizedEquations, localQuotient, polynomialRectangle,
    polynomialCoefficientIdeal, polynomialVariableIdeal,
    centeredPolynomialEquiv, centeredPolynomialEval,
    truncatedFiniteEquiv_symm_mk,
    Ideal.quotEquivOfEq_mk, Ideal.quotQuotEquivQuotSup_quotQuotMk,
    Ideal.quotQuotEquivQuotSup_symm_quotQuotMk,
    FiniteLocalizationComparison.quotientEquiv_mk,
    IsLocalization.lift_eq]

/-- The finite quotient isomorphisms are compatible with every transition
map.  The proof reduces to polynomial generators after the localization
extension theorem; on those generators every comparison is the same
centered polynomial-to-series map. -/
theorem finiteComparison_compatible :
    CofinalFiltration.Compatible actualFiltration formalFiltration
      finiteComparison := by
  intro m n h z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmaps :
      ((Ideal.Quotient.factor (formalFiltration.decreasing h)).comp
        (finiteComparison n).toRingHom).comp
        ((Ideal.Quotient.mk (actualLevel n)).comp localQuotient) =
      ((finiteComparison m).toRingHom.comp
        (Ideal.Quotient.factor (actualFiltration.decreasing h))).comp
        ((Ideal.Quotient.mk (actualLevel n)).comp localQuotient) := by
    apply IsLocalization.ringHom_ext markIdeal.primeCompl
    apply RingHom.ext
    intro p
    simp [RingHom.comp_apply, finiteComparison_algebraMap,
      Ideal.Quotient.factor_mk, actualLevel, localQuotient]
  simpa [RingHom.comp_apply] using congrArg (fun f => f y) hmaps

/-- The completion of the actual centered marked local ring is the
completion of the actual centered formal-equation quotient. -/
noncomputable def actualCompletionEquivFormalCompletion :
    AdicCompletion (maximalIdeal CenteredMarkedLocal) CenteredMarkedLocal ≃+*
      AdicCompletion (maximalIdeal (AhatAt Integral.dpsR0))
        (AhatAt Integral.dpsR0) :=
  CofinalFiltration.completionEquiv actualFiltration formalFiltration
    finiteComparison finiteComparison_compatible


/-- A ring equivalence induces compatible equivalences on all finite
quotients by corresponding ideals. -/
noncomputable def quotientEquivOfRingEquiv
    {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (I : Ideal R) :
    (R ⧸ I) ≃+* (T ⧸ I.map e.toRingHom) := by
  let f : R →+* (T ⧸ I.map e.toRingHom) :=
    (Ideal.Quotient.mk (I.map e.toRingHom)).comp e.toRingHom
  have hker : RingHom.ker f = I := by
    dsimp [f]
    rw [← RingHom.comap_ker, Ideal.mk_ker,
      Ideal.comap_map_of_surjective' _ e.surjective]
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f:=f) (Ideal.Quotient.mk_surjective.comp e.surjective))

@[simp] theorem quotientEquivOfRingEquiv_mk
    {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (I : Ideal R) (x : R) :
    quotientEquivOfRingEquiv e I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (I.map e.toRingHom) (e x) := by
  simp [quotientEquivOfRingEquiv]

/-- The induced isomorphism at each maximal-adic finite level. -/
noncomputable def maximalLevelEquiv
    {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T]
    (e : R ≃+* T) (n : Nat) :
    (R ⧸ maximalIdeal R ^ n) ≃+* (T ⧸ maximalIdeal T ^ n) :=
  (quotientEquivOfRingEquiv e (maximalIdeal R ^ n)).trans
    (Ideal.quotEquivOfEq (by
      rw [Ideal.map_pow, RingEquiv.map_ringEquiv_maximalIdeal]))

theorem maximalLevelEquiv_compatible
    {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T]
    (e : R ≃+* T) :
    CofinalFiltration.Compatible
      (CofinalFiltration.powers (maximalIdeal R))
      (CofinalFiltration.powers (maximalIdeal T))
      (maximalLevelEquiv e) := by
  intro m n h z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp [maximalLevelEquiv, quotientEquivOfRingEquiv,
    Ideal.Quotient.factor_mk]

/-- Completion is invariant under a ring equivalence, with the maximal
ideals transported by that equivalence. -/
noncomputable def completionEquivOfRingEquiv
    {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T]
    (e : R ≃+* T) :
    AdicCompletion (maximalIdeal R) R ≃+*
      AdicCompletion (maximalIdeal T) T :=
  CofinalFiltration.completionEquiv
    (CofinalFiltration.powers (maximalIdeal R))
    (CofinalFiltration.powers (maximalIdeal T))
    (maximalLevelEquiv e) (maximalLevelEquiv_compatible e)

/-- The integral centered formal quotient has the actual 151-variable
model over the localized integers. -/
noncomputable def integralFormalModel :
    AhatAt Integral.dpsR0 ≃+* MvPowerSeries (Fin 151) Integral.R0 :=
  Classical.choice IntegralPrimeModels.actual_local_models.1

/-- Final mixed-characteristic completion theorem for the centered marked
DPS48 local ring.  The coefficient ring is completed from Z_(3) to Z_3;
it is never identified with Z_3 before completion. -/
noncomputable def actualThreeAdicCompletion :
    AdicCompletion (maximalIdeal CenteredMarkedLocal) CenteredMarkedLocal ≃+*
      MvPowerSeries (Fin 151) (PadicInt 3) :=
  actualCompletionEquivFormalCompletion.trans
    ((completionEquivOfRingEquiv integralFormalModel).trans
      (MixedAdicCoefficientComparison.completionEquiv
        (σ:=Fin 151) 3))

end
end Brent.Paper2.IntegralLocalCompletionBridge
