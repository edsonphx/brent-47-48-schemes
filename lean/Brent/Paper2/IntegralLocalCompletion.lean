import Brent.Paper2.IntegralConsequences
import Brent.Formal.MixedAdicCoefficientComparison
import Brent.Formal.TruncatedPolynomialComparison
import Brent.Formal.PrimePowerCoefficientComparison
import Brent.Paper2.IntegralPrimeModels
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact finite mixed-adic comparison for the actual centered Brent
equations. The relation ideal is transported through the coefficient map;
it is never discarded or replaced by its tangent ideal. -/
namespace Brent.Paper2.IntegralLocalCompletion

open Brent.Paper2.Formal
open Brent.Formal
open Brent.Formal.MixedAdicCompleteness
open Brent.Formal.MixedAdicCoefficientComparison
open MvPowerSeries

local instance fact_three_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

local instance zmodPrimePowerNontrivial (p n : Nat) [Fact p.Prime] :
    Nontrivial (ZMod (p^(n+1))) := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpow : 1 < p^(n+1) := by positivity
  letI : NeZero (p^(n+1)) := ⟨by omega⟩
  infer_instance

noncomputable section

abbrev IntegralVariables := Variable Vertex Term48
abbrev IntegralPolynomial := MvPolynomial IntegralVariables Integral.R0
abbrev IntegralSeries := MvPowerSeries IntegralVariables Integral.R0

abbrev polyToSeries : IntegralPolynomial →+* IntegralSeries :=
  MvPolynomial.coeToMvPowerSeries.ringHom

theorem polynomialVariables_map :
    (MvPolynomial.idealOfVars IntegralVariables Integral.R0).map polyToSeries =
      Brent.Formal.mX IntegralVariables Integral.R0 := by
  rw [MvPolynomial.idealOfVars, Brent.Formal.mX,
    Ideal.map_span, ← Set.range_comp]
  have h : polyToSeries ∘ (MvPolynomial.X : IntegralVariables → IntegralPolynomial) =
      MvPowerSeries.X := by
    funext x
    rfl
  rw [h]

/-- Evaluation of a centered polynomial at the marked point, i.e.
at zero in the translated coordinates. -/
def evalAtZero : IntegralPolynomial →+* Integral.R0 :=
  MvPolynomial.eval₂Hom (RingHom.id Integral.R0) (fun _ => 0)

theorem evalAtZero_C (a : Integral.R0) :
    evalAtZero (MvPolynomial.C a) = a := by
  simp [evalAtZero]

theorem evalAtZero_X (x : IntegralVariables) :
    evalAtZero (MvPolynomial.X x) = 0 := by
  simp [evalAtZero]

theorem sub_const_mem_variables (p : IntegralPolynomial) :
    p - MvPolynomial.C (MvPolynomial.coeff 0 p) ∈
      MvPolynomial.idealOfVars IntegralVariables Integral.R0 := by
  classical
  rw [MvPolynomial.idealOfVars, Set.range_eq_image,
    MvPolynomial.mem_ideal_span_X_image]
  intro d hd
  by_contra h
  have hd0 : d = 0 := by
    apply Finsupp.ext
    intro i
    by_contra hi
    exact h ⟨i, Finset.mem_univ i, hi⟩
  subst d
  have hc : (p - MvPolynomial.C (MvPolynomial.coeff 0 p)).coeff 0 = 0 := by
    simp
  exact (MvPolynomial.mem_support_iff.mp hd) hc

theorem evalAtZero_eq_coeff_zero (p : IntegralPolynomial) :
    evalAtZero p = MvPolynomial.coeff 0 p := by
  have hV : MvPolynomial.idealOfVars IntegralVariables Integral.R0 ≤
      RingHom.ker evalAtZero := by
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [evalAtZero]
  have hrest : evalAtZero
      (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) = 0 :=
    RingHom.mem_ker.mp (hV (sub_const_mem_variables p))
  calc
    evalAtZero p =
        evalAtZero (MvPolynomial.C (MvPolynomial.coeff 0 p) +
          (p - MvPolynomial.C (MvPolynomial.coeff 0 p))) := by
            congr 1
            ring
    _ = evalAtZero (MvPolynomial.C (MvPolynomial.coeff 0 p)) +
        evalAtZero (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) := map_add _ _ _
    _ = MvPolynomial.coeff 0 p := by rw [evalAtZero_C, hrest, add_zero]

theorem evalAtZero_ker :
    RingHom.ker evalAtZero = MvPolynomial.idealOfVars IntegralVariables Integral.R0 := by
  apply le_antisymm
  · intro p hp
    have hc : MvPolynomial.coeff 0 p = 0 := by
      simpa [evalAtZero_eq_coeff_zero] using (RingHom.mem_ker.mp hp)
    have hv := sub_const_mem_variables p
    simpa [hc] using hv
  · rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    simp [evalAtZero]

theorem rho3_surjective : Function.Surjective Integral.rho3 := by
  intro z
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(a : Integral.R0), by simp [Integral.rho3_intCast]⟩

theorem rho3_ker :
    RingHom.ker Integral.rho3 = IsLocalRing.maximalIdeal Integral.R0 := by
  letI : IsLocalHom Integral.rho3 :=
    IsLocalHom.of_surjective Integral.rho3 rho3_surjective
  rw [← IsLocalRing.maximalIdeal_comap Integral.rho3]
  simp

def markPolynomial : IntegralPolynomial →+* ZMod 3 :=
  Integral.rho3.comp evalAtZero

theorem markPolynomial_surjective : Function.Surjective markPolynomial :=
  rho3_surjective.comp (by
    intro a
    exact ⟨MvPolynomial.C a, evalAtZero_C a⟩)

def markIdeal : Ideal IntegralPolynomial := RingHom.ker markPolynomial

theorem markIdeal_eq :
    markIdeal = MvPolynomial.idealOfVars IntegralVariables Integral.R0 ⊔
      Ideal.span {MvPolynomial.C (3 : Integral.R0)} := by
  apply le_antisymm
  · intro p hp
    have hr : evalAtZero p ∈ RingHom.ker Integral.rho3 := by
      change Integral.rho3 (evalAtZero p) = 0
      exact RingHom.mem_ker.mp hp
    rw [rho3_ker, MixedAdicCoefficientComparison.local_maximal 3,
      Ideal.mem_span_singleton] at hr
    obtain ⟨a, ha⟩ := hr
    have hv : p - MvPolynomial.C (evalAtZero p) ∈
        MvPolynomial.idealOfVars IntegralVariables Integral.R0 := by
      rw [← evalAtZero_ker]
      simp [evalAtZero]
    have hc : MvPolynomial.C (evalAtZero p) ∈
        Ideal.span {MvPolynomial.C (3 : Integral.R0)} := by
      rw [ha, map_mul]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup.mpr ⟨_, hv, _, hc, by ring⟩
  · apply sup_le
    · rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change markPolynomial (MvPolynomial.X i) = 0
      simp [markPolynomial, evalAtZero]
    · rw [Ideal.span_singleton_le_iff_mem]
      change markPolynomial (MvPolynomial.C (3 : Integral.R0)) = 0
      simp [markPolynomial, evalAtZero, Integral.rho3_intCast]

theorem markIdeal_isMaximal : markIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective markPolynomial markPolynomial_surjective

theorem markIdeal_map_inclusion :
    markIdeal.map polyToSeries =
      IsLocalRing.maximalIdeal IntegralSeries := by
  rw [markIdeal_eq, Ideal.map_sup, polynomialVariables_map,
    Ideal.map_span, Set.image_singleton]
  change Brent.Formal.mX IntegralVariables Integral.R0 ⊔
      Ideal.span {MvPowerSeries.C (3 : Integral.R0)} =
    IsLocalRing.maximalIdeal IntegralSeries
  rw [MixedAdicCompleteness.maximalIdeal_eq (3 : Integral.R0)
    (MixedAdicCoefficientComparison.local_maximal 3)]
  exact sup_comm

/-- The polynomial coordinate change used in the marked chart. -/
def centeredPolynomialEval (q : Decomposition Integral.R0 Vertex Term48) :
    IntegralPolynomial →+* IntegralPolynomial :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : Integral.R0 →+* IntegralPolynomial)
    (fun x => MvPolynomial.C (q.coordinates x) + MvPolynomial.X x)

def centeredSeriesEval (q : Decomposition Integral.R0 Vertex Term48) :
    IntegralPolynomial →+* IntegralSeries :=
  MvPolynomial.eval₂Hom (MvPowerSeries.C : Integral.R0 →+* IntegralSeries)
    (fun x => MvPowerSeries.C (q.coordinates x) + MvPowerSeries.X x)

def centeredPolynomialEquation
    (q : Decomposition Integral.R0 Vertex Term48) (e : E48) :
    IntegralPolynomial :=
  centeredPolynomialEval q (equation Integral.R0 Vertex Term48 e.1 e.2.1 e.2.2)

/-- The inverse translation of the centered polynomial coordinates. -/
def uncenteredPolynomialEval (q : Decomposition Integral.R0 Vertex Term48) :
    IntegralPolynomial →+* IntegralPolynomial :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : Integral.R0 →+* IntegralPolynomial)
    (fun x => MvPolynomial.C (-q.coordinates x) + MvPolynomial.X x)

theorem uncentered_comp_centered (q : Decomposition Integral.R0 Vertex Term48) :
    (uncenteredPolynomialEval q).comp (centeredPolynomialEval q) =
      RingHom.id IntegralPolynomial := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
  · intro x
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
    ring

theorem centered_comp_uncentered (q : Decomposition Integral.R0 Vertex Term48) :
    (centeredPolynomialEval q).comp (uncenteredPolynomialEval q) =
      RingHom.id IntegralPolynomial := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
  · intro x
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
    ring

def centeredPolynomialEquiv (q : Decomposition Integral.R0 Vertex Term48) :
    IntegralPolynomial ≃+* IntegralPolynomial :=
  RingEquiv.ofBijective (centeredPolynomialEval q) ⟨
    (fun x y hxy => by
      have hh := congrArg (uncenteredPolynomialEval q) hxy
      have hleft (z : IntegralPolynomial) :
          uncenteredPolynomialEval q (centeredPolynomialEval q z) = z := by
        have := congrArg (fun f => f z) (uncentered_comp_centered q)
        simpa [RingHom.comp_apply] using this
      rw [hleft x, hleft y] at hh
      exact hh),
    (fun y => by
      refine ⟨uncenteredPolynomialEval q y, ?_⟩
      have := congrArg (fun f => f y) (centered_comp_uncentered q)
      simpa [RingHom.comp_apply] using this)⟩

def centeredPolynomialIdeal (q : Decomposition Integral.R0 Vertex Term48) :
    Ideal IntegralPolynomial :=
  Ideal.span (Set.range (centeredPolynomialEquation q))

theorem centeredPolynomialEval_coe
    (q : Decomposition Integral.R0 Vertex Term48) (p : IntegralPolynomial) :
    polyToSeries (centeredPolynomialEval q p) =
        centeredSeriesEval q p := by
  have h :
      polyToSeries.comp (centeredPolynomialEval q) =
          centeredSeriesEval q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [centeredPolynomialEval, centeredSeriesEval,
        polyToSeries]
    · intro x
      simp [centeredPolynomialEval, centeredSeriesEval,
        TruncatedPolynomialComparison.inclusion]
  exact DFunLike.congr_fun h p

theorem centeredPolynomialEquation_coe
    (q : Decomposition Integral.R0 Vertex Term48) (e : E48) :
    polyToSeries (centeredPolynomialEquation q e) =
        eqAt q e := by
  rw [centeredPolynomialEquation, centeredPolynomialEval_coe]
  rfl

theorem centeredPolynomialIdeal_eq_map (q : Decomposition Integral.R0 Vertex Term48) :
    centeredPolynomialIdeal q =
      (Brent.brentIdeal Integral.R0 Vertex Term48).map (centeredPolynomialEval q) := by
  rw [centeredPolynomialIdeal, Brent.brentIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

theorem markPolynomial_comp_centeredPolynomialEval :
    markPolynomial.comp (centeredPolynomialEval Integral.dpsR0) =
      Integral.rho3.comp (MvPolynomial.eval Integral.dpsR0.coordinates) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [markPolynomial, evalAtZero, centeredPolynomialEval]
  · intro x
    simp [markPolynomial, evalAtZero, centeredPolynomialEval]

def originalMarkPolynomial : IntegralPolynomial →+* ZMod 3 :=
  Integral.rho3.comp (MvPolynomial.eval Integral.dpsR0.coordinates)

theorem originalMarkPolynomial_surjective :
    Function.Surjective originalMarkPolynomial :=
  rho3_surjective.comp (by
    intro a
    exact ⟨MvPolynomial.C a, by simp [originalMarkPolynomial]⟩)

def originalMarkIdeal : Ideal IntegralPolynomial :=
  RingHom.ker originalMarkPolynomial

theorem originalMarkIdeal_isMaximal : originalMarkIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective originalMarkPolynomial
    originalMarkPolynomial_surjective

abbrev originalCoordinateRing :=
  IntegralPolynomial ⧸ Brent.brentIdeal Integral.R0 Vertex Term48

def originalCoordinateMarkHom : originalCoordinateRing →+* ZMod 3 :=
  Ideal.Quotient.lift (Brent.brentIdeal Integral.R0 Vertex Term48)
    originalMarkPolynomial (by
      apply Ideal.span_le.mpr
      rintro _ ⟨e, rfl⟩
      change Integral.rho3
        (MvPolynomial.eval Integral.dpsR0.coordinates
          (equation Integral.R0 Vertex Term48 e.1 e.2.1 e.2.2)) = 0
      rw [Brent.eval_equation, Integral.dpsR0_solves, sub_self]
      simp)

theorem originalCoordinateMarkHom_surjective :
    Function.Surjective originalCoordinateMarkHom := by
  intro z
  obtain ⟨p,hp⟩ := originalMarkPolynomial_surjective z
  refine ⟨Ideal.Quotient.mk _ p, ?_⟩
  simp [originalCoordinateMarkHom, hp]

def originalCoordinateMarkIdeal : Ideal originalCoordinateRing :=
  RingHom.ker originalCoordinateMarkHom

theorem originalCoordinateMarkIdeal_isMaximal :
    originalCoordinateMarkIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective originalCoordinateMarkHom
    originalCoordinateMarkHom_surjective

theorem originalCoordinateMarkIdeal_comap :
    originalCoordinateMarkIdeal.comap
      (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48)) =
        originalMarkIdeal := by
  rw [originalCoordinateMarkIdeal, ← RingHom.comap_ker]
  simp [originalCoordinateMarkHom]

theorem originalCoordinateMarkIdeal_eq_map :
    originalCoordinateMarkIdeal =
      originalMarkIdeal.map
        (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48)) := by
  calc
    originalCoordinateMarkIdeal =
        (originalCoordinateMarkIdeal.comap
          (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48))).map
          (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48)) := by
            symm
            exact Ideal.map_comap_of_surjective _
              Ideal.Quotient.mk_surjective originalCoordinateMarkIdeal
    _ = originalMarkIdeal.map
          (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48)) := by
            rw [originalCoordinateMarkIdeal_comap]

theorem originalMarkIdeal_map_centered :
    originalMarkIdeal.map (centeredPolynomialEval Integral.dpsR0) = markIdeal := by
  have hcomap :
      markIdeal.comap (centeredPolynomialEval Integral.dpsR0) = originalMarkIdeal := by
    rw [markIdeal, originalMarkIdeal, ← RingHom.comap_ker,
      markPolynomial_comp_centeredPolynomialEval]
  calc
    markIdeal =
        (markIdeal.comap (centeredPolynomialEval Integral.dpsR0)).map
          (centeredPolynomialEval Integral.dpsR0) := by
            symm
            exact Ideal.map_comap_of_surjective _
              (centeredPolynomialEquiv Integral.dpsR0).surjective markIdeal
    _ = originalMarkIdeal.map (centeredPolynomialEval Integral.dpsR0) := by
          rw [hcomap]

theorem centeredPolynomialIdeal_map
    (q : Decomposition Integral.R0 Vertex Term48) :
    (centeredPolynomialIdeal q).map polyToSeries = idealAt q := by
  rw [centeredPolynomialIdeal, idealAt, Ideal.map_span, ← Set.range_comp]
  congr 1
  funext e
  exact centeredPolynomialEquation_coe q e

theorem evalAtZero_centeredPolynomialEval
    (q : Decomposition Integral.R0 Vertex Term48) (p : IntegralPolynomial) :
    evalAtZero (centeredPolynomialEval q p) =
      MvPolynomial.eval q.coordinates p := by
  have h :
      evalAtZero.comp (centeredPolynomialEval q) =
        MvPolynomial.eval q.coordinates := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAtZero, centeredPolynomialEval]
    · intro x
      simp [evalAtZero, centeredPolynomialEval]
  exact DFunLike.congr_fun h p

theorem centeredPolynomialIdeal_le_markIdeal
    (hq : Integral.dpsR0.Solves) :
    centeredPolynomialIdeal Integral.dpsR0 ≤ markIdeal := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e, rfl⟩
  have heval :
      evalAtZero (centeredPolynomialEquation Integral.dpsR0 e) = 0 := by
    rw [centeredPolynomialEquation, evalAtZero_centeredPolynomialEval]
    rw [Brent.eval_equation]
    rw [hq e.1 e.2.1 e.2.2, sub_self]
  have hV : centeredPolynomialEquation Integral.dpsR0 e ∈
      MvPolynomial.idealOfVars IntegralVariables Integral.R0 :=
    by rw [← evalAtZero_ker]; exact RingHom.mem_ker.mpr heval
  rw [markIdeal_eq]
  exact le_sup_left hV

abbrev IntegralCoordinateRing :=
  IntegralPolynomial ⧸ centeredPolynomialIdeal Integral.dpsR0

def coordinateMarkHom : IntegralCoordinateRing →+* ZMod 3 :=
  Ideal.Quotient.lift (centeredPolynomialIdeal Integral.dpsR0)
    markPolynomial (fun _ h =>
      RingHom.mem_ker.mp
        (centeredPolynomialIdeal_le_markIdeal Integral.dpsR0_solves h))

theorem coordinateMarkHom_surjective :
    Function.Surjective coordinateMarkHom := by
  intro z
  obtain ⟨p,hp⟩ := markPolynomial_surjective z
  refine ⟨Ideal.Quotient.mk _ p, ?_⟩
  simp [coordinateMarkHom, hp]

def coordinateMarkIdeal : Ideal IntegralCoordinateRing :=
  RingHom.ker coordinateMarkHom

theorem coordinateMarkIdeal_isMaximal : coordinateMarkIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective coordinateMarkHom coordinateMarkHom_surjective

local instance coordinateMarkIdeal_isMaximal_inst : coordinateMarkIdeal.IsMaximal :=
  coordinateMarkIdeal_isMaximal

theorem coordinateMarkIdeal_comap :
    coordinateMarkIdeal.comap
      (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)) = markIdeal := by
  rw [coordinateMarkIdeal, ← RingHom.comap_ker]
  simp [coordinateMarkHom]

theorem coordinateMarkIdeal_eq_map :
    coordinateMarkIdeal =
      markIdeal.map (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)) := by
  calc
    coordinateMarkIdeal =
        (coordinateMarkIdeal.comap
          (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0))).map
          (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)) := by
            symm
            exact Ideal.map_comap_of_surjective _
              Ideal.Quotient.mk_surjective coordinateMarkIdeal
    _ = markIdeal.map
          (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)) := by
            rw [coordinateMarkIdeal_comap]

def originalToCentered :
    originalCoordinateRing ≃+* IntegralCoordinateRing :=
  CofinalFiltration.quotientEquivOfRingEquiv
    (centeredPolynomialEquiv Integral.dpsR0)
    (Brent.brentIdeal Integral.R0 Vertex Term48)
    (centeredPolynomialIdeal Integral.dpsR0)
    (centeredPolynomialIdeal_eq_map Integral.dpsR0)

theorem originalToCentered_mk (p : IntegralPolynomial) :
    originalToCentered (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (centeredPolynomialEval Integral.dpsR0 p) := by
  rfl

theorem originalToCentered_markIdeal :
    originalCoordinateMarkIdeal.map originalToCentered.toRingHom =
      coordinateMarkIdeal := by
  have hcomp :
      originalToCentered.toRingHom.comp
        (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48)) =
      (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)).comp
        (centeredPolynomialEval Integral.dpsR0) := by
    apply RingHom.ext
    intro p
    simp [originalToCentered_mk]
  calc
    originalCoordinateMarkIdeal.map originalToCentered.toRingHom =
        (originalMarkIdeal.map
          (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48))).map
            originalToCentered.toRingHom := by
              rw [originalCoordinateMarkIdeal_eq_map]
    _ = originalMarkIdeal.map
          (originalToCentered.toRingHom.comp
            (Ideal.Quotient.mk (Brent.brentIdeal Integral.R0 Vertex Term48))) := by
              rw [Ideal.map_map]
    _ = originalMarkIdeal.map
          ((Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)).comp
            (centeredPolynomialEval Integral.dpsR0)) := by
              rw [hcomp]
    _ = (originalMarkIdeal.map (centeredPolynomialEval Integral.dpsR0)).map
          (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)) := by
              rw [← Ideal.map_map]
    _ = coordinateMarkIdeal := by
              rw [originalMarkIdeal_map_centered, coordinateMarkIdeal_eq_map]

def seriesResidue : IntegralSeries →+* ZMod 3 :=
  Integral.rho3.comp MvPowerSeries.constantCoeff

theorem idealAt_le_seriesResidue_ker :
    idealAt Integral.dpsR0 ≤ RingHom.ker seriesResidue := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e, rfl⟩
  change Integral.rho3 (MvPowerSeries.constantCoeff (eqAt Integral.dpsR0 e)) = 0
  rw [constantCoeff_eqAt Integral.dpsR0_solves e]
  simp

def centeredResidue : AhatAt Integral.dpsR0 →+* ZMod 3 :=
  Ideal.Quotient.lift (idealAt Integral.dpsR0) seriesResidue
    (fun _ h => idealAt_le_seriesResidue_ker h)

theorem centeredResidue_surjective : Function.Surjective centeredResidue := by
  intro z
  obtain ⟨a, ha⟩ := rho3_surjective z
  refine ⟨Ideal.Quotient.mk _ (MvPowerSeries.C a), ?_⟩
  simp [centeredResidue, seriesResidue, ha]

/-- The completion of the actual centered formal quotient at its mixed
maximal ideal is the 151-variable p-adic series ring. This uses the
unconditional integral chart, then the genuine mixed-adic completion
comparison; it does not identify local integers with p-adic integers. -/
local instance centeredFormalNontrivial : Nontrivial (AhatAt Integral.dpsR0) := by
  obtain ⟨a, ha⟩ := centeredResidue_surjective 1
  refine nontrivial_of_ne a 0 ?_
  intro hz
  rw [hz, map_zero] at ha
  exact zero_ne_one ha

theorem centeredFormalMaximalIdeal_eq :
    IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0) =
      (IsLocalRing.maximalIdeal IntegralSeries).map
        (Ideal.Quotient.mk (idealAt Integral.dpsR0)) := by
  letI : IsLocalHom (Ideal.Quotient.mk (idealAt Integral.dpsR0)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  exact (IsLocalRing.map_maximalIdeal_of_surjective
    (Ideal.Quotient.mk (idealAt Integral.dpsR0)) Ideal.Quotient.mk_surjective).symm

def centeredK (n : Nat) : Ideal IntegralPolynomial :=
  centeredPolynomialIdeal Integral.dpsR0 ⊔ markIdeal^n

theorem variables_le_markIdeal :
    MvPolynomial.idealOfVars IntegralVariables Integral.R0 ≤ markIdeal := by
  rw [markIdeal_eq]
  exact le_sup_left

theorem seriesVariables_le_maximal :
    Brent.Formal.mX IntegralVariables Integral.R0 ≤
      IsLocalRing.maximalIdeal IntegralSeries := by
  rw [← polynomialVariables_map, ← markIdeal_map_inclusion]
  exact Ideal.map_mono variables_le_markIdeal

theorem centeredK_antitone : Antitone centeredK := by
  intro m n h
  unfold centeredK
  exact sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

theorem centeredK_polynomialIdeal (n : Nat) :
    TruncatedPolynomialComparison.polynomialIdealOf centeredK n =
      centeredPolynomialIdeal Integral.dpsR0 ⊔ markIdeal^n := by
  unfold TruncatedPolynomialComparison.polynomialIdealOf centeredK
  exact sup_eq_left.mpr
    ((Ideal.pow_right_mono variables_le_markIdeal n).trans le_sup_right)

theorem centeredK_seriesIdeal (n : Nat) :
    TruncatedPolynomialComparison.seriesIdealOf centeredK n =
      idealAt Integral.dpsR0 ⊔
        (IsLocalRing.maximalIdeal IntegralSeries)^n := by
  rw [TruncatedPolynomialComparison.seriesIdealOf, centeredK,
    Ideal.map_sup, Ideal.map_pow, centeredPolynomialIdeal_map,
    markIdeal_map_inclusion]
  have hpow : (Brent.Formal.mX IntegralVariables Integral.R0)^n ≤
      (IsLocalRing.maximalIdeal IntegralSeries)^n :=
    Ideal.pow_right_mono seriesVariables_le_maximal n
  exact sup_eq_left.mpr (le_sup_of_le_right hpow)

def centeredFormalFiniteEquiv (n : Nat) :
    (IntegralCoordinateRing ⧸ coordinateMarkIdeal^n) ≃+*
      (AhatAt Integral.dpsR0 ⧸
        (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0))^n) := by
  have hC :
      coordinateMarkIdeal^n =
        (markIdeal^n).map
          (Ideal.Quotient.mk (centeredPolynomialIdeal Integral.dpsR0)) := by
    rw [coordinateMarkIdeal_eq_map, Ideal.map_pow]
  have hQ :
      (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0))^n =
        ((IsLocalRing.maximalIdeal IntegralSeries)^n).map
          (Ideal.Quotient.mk (idealAt Integral.dpsR0)) := by
    rw [centeredFormalMaximalIdeal_eq, Ideal.map_pow]
  have hpoly := centeredK_polynomialIdeal n
  have hseries := centeredK_seriesIdeal n
  exact
    (Ideal.quotEquivOfEq hC).trans
      ((DoubleQuot.quotQuotEquivQuotSup
        (centeredPolynomialIdeal Integral.dpsR0) (markIdeal^n)).trans
        ((Ideal.quotEquivOfEq hpoly.symm).trans
          ((TruncatedPolynomialComparison.finiteEquivOf centeredK n).symm.trans
            ((Ideal.quotEquivOfEq hseries).trans
              ((DoubleQuot.quotQuotEquivQuotSup
                (idealAt Integral.dpsR0)
                ((IsLocalRing.maximalIdeal IntegralSeries)^n)).symm.trans
                  (Ideal.quotEquivOfEq hQ).symm)))))

/-- The completion of the actual centered formal quotient at its mixed
maximal ideal is the 151-variable p-adic series ring. This uses the
unconditional integral chart, then the genuine mixed-adic completion
comparison; it does not identify local integers with p-adic integers. -/
theorem centeredFormalMaximalCompletion :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0))
        (AhatAt Integral.dpsR0) ≃+*
        MvPowerSeries (Fin 151) (PadicInt 3)) := by
  letI : Nontrivial (AhatAt Integral.dpsR0) := centeredFormalNontrivial
  let e : AhatAt Integral.dpsR0 ≃+*
      MvPowerSeries (Fin 151) Integral.R0 :=
    Classical.choice IntegralPrimeModels.actual_local_models.1
  letI : IsLocalHom e.toRingHom :=
    IsLocalHom.of_surjective e.toRingHom e.surjective
  letI : IsLocalHom e.symm.toRingHom :=
    IsLocalHom.of_surjective e.symm.toRingHom e.symm.surjective
  have hmax :
      (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0)).map e.toRingHom =
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 151) Integral.R0) :=
    IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
  let eComp := CofinalFiltration.completionEquivOfRingEquiv e
    (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0))
    (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 151) Integral.R0)) hmax
  exact ⟨eComp.trans
    (MixedAdicCoefficientComparison.completionEquiv (σ:=Fin 151) 3)⟩

abbrev IntegralMarkedLocalRing :=
  Localization.AtPrime coordinateMarkIdeal

def integralLocalFiltration :
    CofinalFiltration (IsLocalRing.maximalIdeal IntegralMarkedLocalRing) where
  level n := (coordinateMarkIdeal^n).map
    (algebraMap IntegralCoordinateRing IntegralMarkedLocalRing)
  decreasing := fun m n h =>
    Ideal.map_mono (Ideal.pow_le_pow_right h)
  lower n := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega))
  upper n := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    rfl

def coordinateFiltration :
    CofinalFiltration coordinateMarkIdeal :=
  CofinalFiltration.powers coordinateMarkIdeal

def localFiniteEquiv (n : Nat) :
    (IntegralMarkedLocalRing ⧸ (integralLocalFiltration).level n) ≃+*
      (IntegralCoordinateRing ⧸ coordinateMarkIdeal^n) := by
  letI : coordinateMarkIdeal.IsMaximal := coordinateMarkIdeal_isMaximal
  exact FiniteLocalizationComparison.quotientEquiv coordinateMarkIdeal
    (coordinateMarkIdeal^n) (by exact le_rfl)

theorem localFiniteEquiv_compatible :
    CofinalFiltration.Compatible integralLocalFiltration coordinateFiltration
      localFiniteEquiv := by
  letI : coordinateMarkIdeal.IsMaximal := coordinateMarkIdeal_isMaximal
  intro m n h z
  exact RingHom.congr_fun
    (FiniteLocalizationComparison.quotientEquiv_compatible
      coordinateMarkIdeal (coordinateMarkIdeal^n) (by exact le_rfl)
      (coordinateMarkIdeal^m) (by exact le_rfl)
      (Ideal.pow_le_pow_right h)) z

@[simp] theorem centeredFormalFiniteEquiv_mk (n : Nat)
    (p : IntegralPolynomial) :
    centeredFormalFiniteEquiv n
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p)) =
        Ideal.Quotient.mk _
          (Ideal.Quotient.mk _ (polyToSeries p)) := by
  unfold centeredFormalFiniteEquiv
  simp only [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    DoubleQuot.quotQuotEquivQuotSup_quotQuotMk,
    TruncatedPolynomialComparison.finiteEquivOf_symm_mk,
    DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk] <;> rfl

theorem centeredFormalFiniteEquiv_compatible :
    CofinalFiltration.Compatible coordinateFiltration
      (CofinalFiltration.powers
        (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0)))
      centeredFormalFiniteEquiv := by
  intro m n h z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [centeredFormalFiniteEquiv_mk]

/-- Once the finite centered comparison is known to commute with
the truncation maps, localization and the polynomial/formal comparison
give the completion of the actual marked polynomial local ring. -/
theorem actualMarkedLocalCompletion_of_compatibility
    (hcompat :
      CofinalFiltration.Compatible coordinateFiltration
        (CofinalFiltration.powers
          (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0)))
        centeredFormalFiniteEquiv) :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal IntegralMarkedLocalRing)
        IntegralMarkedLocalRing ≃+*
        MvPowerSeries (Fin 151) (PadicInt 3)) := by
  let e (n : Nat) := (localFiniteEquiv n).trans (centeredFormalFiniteEquiv n)
  have he :
      CofinalFiltration.Compatible integralLocalFiltration
        (CofinalFiltration.powers
          (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0))) e :=
    CofinalFiltration.Compatible.trans integralLocalFiltration coordinateFiltration
      (CofinalFiltration.powers
        (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0)))
      localFiniteEquiv centeredFormalFiniteEquiv localFiniteEquiv_compatible hcompat
  let eComp := CofinalFiltration.completionEquiv integralLocalFiltration
    (CofinalFiltration.powers
      (IsLocalRing.maximalIdeal (AhatAt Integral.dpsR0))) e he
  exact ⟨eComp.trans (Classical.choice centeredFormalMaximalCompletion)⟩

/-- The actual marked integral Brent local ring has completed
local ring Z₃[[X₁,…,X₁₅₁]]. -/
theorem actualMarkedLocalCompletion :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal IntegralMarkedLocalRing)
        IntegralMarkedLocalRing ≃+*
        MvPowerSeries (Fin 151) (PadicInt 3)) :=
  actualMarkedLocalCompletion_of_compatibility centeredFormalFiniteEquiv_compatible

/-- The original and centered coordinate marks agree under the explicit
translation, before localization or completion. -/
theorem originalToCentered_residue :
    coordinateMarkHom.comp originalToCentered.toRingHom =
      originalCoordinateMarkHom := by
  apply RingHom.ext
  intro z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  change coordinateMarkHom (originalToCentered (Ideal.Quotient.mk _ r)) =
    originalCoordinateMarkHom (Ideal.Quotient.mk _ r)
  rw [originalToCentered_mk]
  change markPolynomial (centeredPolynomialEval Integral.dpsR0 r) =
    originalMarkPolynomial r
  exact RingHom.congr_fun markPolynomial_comp_centeredPolynomialEval r

local instance originalCoordinateMarkIdeal_isMaximal_inst :
    originalCoordinateMarkIdeal.IsMaximal :=
  originalCoordinateMarkIdeal_isMaximal

/-- The marked localization of the original, uncentered Brent quotient
over the local integers. -/
abbrev OriginalMarkedLocalRing := Localization.AtPrime originalCoordinateMarkIdeal

/-- Localization respects the explicit coordinate translation and its
residue mark. This identifies the original local ring, not just its
centered presentation. -/
def originalToCenteredLocal :
    OriginalMarkedLocalRing ≃+* IntegralMarkedLocalRing := by
  apply IsLocalization.ringEquivOfRingEquiv
    (M := originalCoordinateMarkIdeal.primeCompl)
    (T := coordinateMarkIdeal.primeCompl)
    OriginalMarkedLocalRing IntegralMarkedLocalRing originalToCentered
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change coordinateMarkHom (originalToCentered x) ≠ 0
    change originalCoordinateMarkHom x ≠ 0 at hx
    have he : coordinateMarkHom (originalToCentered x) =
        originalCoordinateMarkHom x := RingHom.congr_fun originalToCentered_residue x
    rwa [he]
  · intro hy
    refine ⟨originalToCentered.symm y, ?_, originalToCentered.apply_symm_apply y⟩
    change originalCoordinateMarkHom (originalToCentered.symm y) ≠ 0
    change coordinateMarkHom y ≠ 0 at hy
    have he : coordinateMarkHom (originalToCentered (originalToCentered.symm y)) =
        originalCoordinateMarkHom (originalToCentered.symm y) :=
      RingHom.congr_fun originalToCentered_residue (originalToCentered.symm y)
    rw [originalToCentered.apply_symm_apply] at he
    rwa [← he]

/-- The actual completed local ring of the uncentered integral Brent
scheme at the original marked solution is the 151-variable p-adic
series ring. -/
theorem originalMarkedLocalCompletion :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal OriginalMarkedLocalRing)
        OriginalMarkedLocalRing ≃+*
        MvPowerSeries (Fin 151) (PadicInt 3)) := by
  let e := originalToCenteredLocal
  have hm : (IsLocalRing.maximalIdeal OriginalMarkedLocalRing).map e.toRingHom =
      IsLocalRing.maximalIdeal IntegralMarkedLocalRing :=
    IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
  exact ⟨(CofinalFiltration.completionEquivOfRingEquiv e
    (IsLocalRing.maximalIdeal OriginalMarkedLocalRing)
    (IsLocalRing.maximalIdeal IntegralMarkedLocalRing) hm).trans
      (Classical.choice actualMarkedLocalCompletion)⟩

variable {A B D : Type} [CommRing A] [Nontrivial A]
  [CommRing B] [Nontrivial B] [CommRing D] [Nontrivial D]
variable (f : A →+* B)
variable (q : Decomposition A Vertex Term48)

theorem idealAt_map :
    (idealAt q).map (MvPowerSeries.map f) = idealAt (q.map f) := by
  rw [idealAt, idealAt, Ideal.map_span, ← Set.range_comp]
  congr 1
  funext e
  exact IntegralConsequences.eqAt_map f q e

theorem idealAt_map_comp
    (f : A →+* B) (g : A →+* D) (u : B →+* D)
    (hu : u.comp f = g) (q : Decomposition A Vertex Term48) :
    (idealAt (q.map f)).map (MvPowerSeries.map u) = idealAt (q.map g) := by
  rw [idealAt_map]
  have hq : (q.map f).map u = q.map g := by
    apply Decomposition.eq_of_components <;>
      funext s a <;> simp [Decomposition.map, Function.comp_def, hu]
  rw [hq]

/-- The exact finite quotient comparison for the centered Brent chart.
At order n the source remembers both the coefficient ideal (c^n) and
the variable ideal (X)^n; the target retains the actual reduced Brent
equations and the variable truncation. -/
def centeredFiniteComparison
    (hf : Function.Surjective f)
    (c : A) (n : Nat)
    (hc : RingHom.ker f = Ideal.span {c^n}) :
    (AhatAt q ⧸ (rectangle (σ:=Variable Vertex Term48) c n).map
        (Ideal.Quotient.mk (idealAt q))) ≃+*
      (AhatAt (q.map f) ⧸
        (mX (Variable Vertex Term48) B^n).map
          (Ideal.Quotient.mk (idealAt (q.map f)))) := by
  have hL :
      (idealAt q).map (MvPowerSeries.map f) ⊔
          mX (Variable Vertex Term48) B^n =
        idealAt (q.map f) ⊔ mX (Variable Vertex Term48) B^n := by
    rw [idealAt_map]
  exact
    (DoubleQuot.quotQuotEquivQuotSup (idealAt q)
      (rectangle (σ:=Variable Vertex Term48) c n)).trans
      ((finiteEquivRelations f hf (idealAt q) c n hc).trans
        ((Ideal.quotEquivOfEq hL).trans
          (DoubleQuot.quotQuotEquivQuotSup
            (idealAt (q.map f)) (mX (Variable Vertex Term48) B^n)).symm))

@[simp] theorem centeredFiniteComparison_mk
    (hf : Function.Surjective f)
    (c : A) (n : Nat)
    (hc : RingHom.ker f = Ideal.span {c^n})
    (s : MvPowerSeries (Variable Vertex Term48) A) :
    centeredFiniteComparison f hf q c n hc
      (Ideal.Quotient.mk _
        (Ideal.Quotient.mk (idealAt q) s)) =
      Ideal.Quotient.mk _
        (Ideal.Quotient.mk (idealAt (q.map f)) (MvPowerSeries.map f s)) := by
  simp [centeredFiniteComparison, finiteEquivRelations_mk,
    reduceRelations, idealAt_map]

/-- The transition between centered finite quotients after a
coefficient map. This transports the actual equation ideal, not only
the ambient coefficient ring. -/
def centeredTransition
    (u : B →+* D) (qB : Decomposition B Vertex Term48)
    (qD : Decomposition D Vertex Term48)
    {m n : Nat} (h : m ≤ n)
    (hL : (idealAt qB).map (MvPowerSeries.map u) ≤ idealAt qD) :
    (AhatAt qB ⧸ (mX (Variable Vertex Term48) B^n).map
        (Ideal.Quotient.mk (idealAt qB))) →+*
      (AhatAt qD ⧸ (mX (Variable Vertex Term48) D^m).map
        (Ideal.Quotient.mk (idealAt qD))) :=
  (DoubleQuot.quotQuotEquivQuotSup (idealAt qD)
      (mX (Variable Vertex Term48) D^m)).symm.toRingHom.comp
    ((relationTransition u (idealAt qB) (idealAt qD) h hL).comp
      (DoubleQuot.quotQuotEquivQuotSup (idealAt qB)
        (mX (Variable Vertex Term48) B^n)).toRingHom)

def rectangleTransition
    (q : Decomposition A Vertex Term48) (c : A)
    {m n : Nat} (h : m ≤ n) :
    (AhatAt q ⧸ (rectangle (σ:=Variable Vertex Term48) c n).map
        (Ideal.Quotient.mk (idealAt q))) →+*
      (AhatAt q ⧸ (rectangle (σ:=Variable Vertex Term48) c m).map
        (Ideal.Quotient.mk (idealAt q))) :=
  Ideal.Quotient.factor (Ideal.map_mono
    (rectangle_le (σ:=Variable Vertex Term48) c h))

theorem centeredFiniteComparison_compatible
    (f : A →+* B) (g : A →+* D) (u : B →+* D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hu : u.comp f = g)
    (q : Decomposition A Vertex Term48)
    (c : A) {m n : Nat} (h : m ≤ n)
    (hc_n : RingHom.ker f = Ideal.span {c^n})
    (hc_m : RingHom.ker g = Ideal.span {c^m}) :
    (centeredTransition u (q.map f) (q.map g) h
      (le_of_eq (idealAt_map_comp f g u hu q))).comp
        (centeredFiniteComparison f hf q c n hc_n).toRingHom =
      (centeredFiniteComparison g hg q c m hc_m).toRingHom.comp
        (rectangleTransition q c h) := by
  apply RingHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [centeredTransition, rectangleTransition,
    centeredFiniteComparison, finiteEquivRelations_mk,
    relationTransition_mk, reduceRelations, hu]

/-- Every prime-power reduction of the actual local-integer
DPS48 chart has the exact centered finite quotient comparison. The
truncation order is shifted by one so the coefficient quotient is
nontrivial even at the first level. -/
theorem oddPrime_centered_finite (p : Nat) [Fact p.Prime]
    (hodd : p ≠ 2) (n : Nat) :
    (AhatAt (IntegralPrimeModels.localPoint p hodd) ⧸
        (rectangle (σ:=Variable Vertex Term48) (p : IntegralPrimeModels.LocalIntegers p)
          (n+1)).map
          (Ideal.Quotient.mk
            (idealAt (IntegralPrimeModels.localPoint p hodd)))) ≃+*
      (AhatAt ((IntegralPrimeModels.localPoint p hodd).map
          (PrimePowerCoefficientComparison.localReduction p (n+1))) ⧸
        (mX (Variable Vertex Term48) (ZMod (p^(n+1)))^(n+1)).map
          (Ideal.Quotient.mk
            (idealAt ((IntegralPrimeModels.localPoint p hodd).map
              (PrimePowerCoefficientComparison.localReduction p (n+1))))) := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  letI : NeZero (p^(n+1)) := ⟨by
    have hpow : 1 < p^(n+1) := by positivity
    omega⟩
  exact centeredFiniteComparison
    (PrimePowerCoefficientComparison.localReduction p (n+1))
    (PrimePowerCoefficientComparison.localReduction_surjective p (n+1))
    (IntegralPrimeModels.localPoint p hodd)
    (p : IntegralPrimeModels.LocalIntegers p) (n+1)
    (MixedAdicCoefficientComparison.local_kernel_span p (n+1))

theorem localPoint_three_eq :
    IntegralPrimeModels.localPoint 3 (by decide) = Integral.dpsR0 := by
  unfold IntegralPrimeModels.localPoint Integral.dpsR0
  have hu : (IntegralPrimeModels.sixteen_unit 3 (by decide)).unit =
      Integral.unit16.unit := by
    apply Units.ext
    rfl
  rw [hu]

/-- The actual prime-three centered quotient comparisons commute
with every reduction ZMod(3^(n+1)) → ZMod(3^(m+1)). This is the
finite inverse-system compatibility needed before taking the mixed
maximal-adic completion. -/
theorem actual_three_centered_finite_compatible
    {m n : Nat} (h : m ≤ n) :
    (centeredTransition
      (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
        (ZMod (3^(m+1))))
      (Integral.dpsR0.map
        (PrimePowerCoefficientComparison.localReduction 3 (n+1)))
      (Integral.dpsR0.map
        (PrimePowerCoefficientComparison.localReduction 3 (m+1)))
      (Nat.add_le_add_right h 1)
      (le_of_eq (idealAt_map_comp
        (PrimePowerCoefficientComparison.localReduction 3 (n+1))
        (PrimePowerCoefficientComparison.localReduction 3 (m+1))
        (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
          (ZMod (3^(m+1))))
        (PrimePowerCoefficientComparison.localReduction_compatible 3
          (Nat.add_le_add_right h 1)) Integral.dpsR0))).comp
      (centeredFiniteComparison
        (PrimePowerCoefficientComparison.localReduction 3 (n+1))
        (PrimePowerCoefficientComparison.localReduction_surjective 3 (n+1))
        Integral.dpsR0 (3 : Integral.R0) (n+1)
        (MixedAdicCoefficientComparison.local_kernel_span 3 (n+1))).toRingHom =
    (centeredFiniteComparison
      (PrimePowerCoefficientComparison.localReduction 3 (m+1))
      (PrimePowerCoefficientComparison.localReduction_surjective 3 (m+1))
      Integral.dpsR0 (3 : Integral.R0) (m+1)
      (MixedAdicCoefficientComparison.local_kernel_span 3 (m+1))).toRingHom.comp
      (rectangleTransition Integral.dpsR0 (3 : Integral.R0)
        (Nat.add_le_add_right h 1)) := by
  have hu :
      (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
        (ZMod (3^(m+1)))).comp
        (PrimePowerCoefficientComparison.localReduction 3 (n+1)) =
      PrimePowerCoefficientComparison.localReduction 3 (m+1) := by
    exact PrimePowerCoefficientComparison.localReduction_compatible 3
      (Nat.add_le_add_right h 1)
  exact centeredFiniteComparison_compatible
    (PrimePowerCoefficientComparison.localReduction 3 (n+1))
    (PrimePowerCoefficientComparison.localReduction 3 (m+1))
    (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
      (ZMod (3^(m+1))))
    (PrimePowerCoefficientComparison.localReduction_surjective 3 (n+1))
    (PrimePowerCoefficientComparison.localReduction_surjective 3 (m+1))
    hu Integral.dpsR0 (3 : Integral.R0) (Nat.add_le_add_right h 1)
    (MixedAdicCoefficientComparison.local_kernel_span 3 (n+1))
    (MixedAdicCoefficientComparison.local_kernel_span 3 (m+1))

/-- The concrete prime-three instance, with the original marked
integral DPS48 solution and no auxiliary unit-minor assumption. -/
theorem actual_three_centered_finite (n : Nat) :
    (AhatAt Integral.dpsR0 ⧸
        (rectangle (σ:=Variable Vertex Term48) (3 : Integral.R0) (n+1)).map
          (Ideal.Quotient.mk (idealAt Integral.dpsR0))) ≃+*
      (AhatAt (Integral.dpsR0.map
          (PrimePowerCoefficientComparison.localReduction 3 (n+1))) ⧸
        (mX (Variable Vertex Term48) (ZMod (3^(n+1)))^(n+1)).map
          (Ideal.Quotient.mk
            (idealAt (Integral.dpsR0.map
              (PrimePowerCoefficientComparison.localReduction 3 (n+1))))) := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [← localPoint_three_eq]
  exact oddPrime_centered_finite 3 (by decide) n

end
end Brent.Paper2.IntegralLocalCompletion
