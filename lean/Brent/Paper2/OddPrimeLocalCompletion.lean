import Brent.Paper2.IntegralPrimeModels
import Brent.Paper2.FieldLocalCompletion
import Brent.Formal.MixedAdicCoefficientComparison
import Brent.Formal.TruncatedPolynomialComparison
import Brent.Formal.FiniteLocalizationComparison

/-! Odd-prime completion of the ORIGINAL marked polynomial Brent scheme.
This generalizes the finite-level comparison at three without modifying
its established dependency graph. At an odd prime the original scaled
table can be normalized by the unit 16; the extra arithmetic condition
is exactly a selected unit 2153-square Jacobian minor. -/

namespace Brent.Paper2.OddPrimeLocalCompletion
open Brent.Formal Brent.Paper2.Formal IntegralPrimeModels
open MvPowerSeries
noncomputable section

variable (ell : Nat) [Fact ell.Prime]

abbrev P := MvPolynomial V48 (LocalIntegers ell)
abbrev S := MvPowerSeries V48 (LocalIntegers ell)
abbrev polyToSeries : P ell →+* S ell := MvPolynomial.coeToMvPowerSeries.ringHom

theorem localPoint_solves (hodd : ell ≠ 2) : (localPoint ell hodd).Solves :=
  Integral.dpsOfUnit_solves (LocalIntegers ell)
    (sixteen_unit ell hodd).unit (sixteen_unit ell hodd).unit_spec

theorem polynomialVariables_map :
    (MvPolynomial.idealOfVars V48 (LocalIntegers ell)).map (polyToSeries ell) =
      Brent.Formal.mX V48 (LocalIntegers ell) := by
  rw [MvPolynomial.idealOfVars, Brent.Formal.mX,
    Ideal.map_span, ← Set.range_comp]
  have h : (polyToSeries ell) ∘ (MvPolynomial.X : V48 → (P ell)) =
      MvPowerSeries.X := by
    funext x
    rfl
  rw [h]

/-- Evaluation of a centered polynomial at the marked point, i.e.
at zero in the translated coordinates. -/
def evalAtZero : (P ell) →+* (LocalIntegers ell) :=
  MvPolynomial.eval₂Hom (RingHom.id (LocalIntegers ell)) (fun _ => 0)

theorem evalAtZero_C (a : (LocalIntegers ell)) :
    (evalAtZero ell) (MvPolynomial.C a) = a := by
  simp [evalAtZero]

theorem evalAtZero_X (x : V48) :
    (evalAtZero ell) (MvPolynomial.X x) = 0 := by
  simp [evalAtZero]

theorem sub_const_mem_variables (p : (P ell)) :
    p - MvPolynomial.C (MvPolynomial.coeff 0 p) ∈
      MvPolynomial.idealOfVars V48 (LocalIntegers ell) := by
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

theorem evalAtZero_eq_coeff_zero (p : (P ell)) :
    (evalAtZero ell) p = MvPolynomial.coeff 0 p := by
  have hV : MvPolynomial.idealOfVars V48 (LocalIntegers ell) ≤
      RingHom.ker (evalAtZero ell) := by
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [evalAtZero]
  have hrest : (evalAtZero ell)
      (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) = 0 :=
    RingHom.mem_ker.mp (hV ((sub_const_mem_variables ell) p))
  calc
    (evalAtZero ell) p =
        (evalAtZero ell) (MvPolynomial.C (MvPolynomial.coeff 0 p) +
          (p - MvPolynomial.C (MvPolynomial.coeff 0 p))) := by
            congr 1
            ring
    _ = (evalAtZero ell) (MvPolynomial.C (MvPolynomial.coeff 0 p)) +
        (evalAtZero ell) (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) := map_add _ _ _
    _ = MvPolynomial.coeff 0 p := by rw [evalAtZero_C, hrest, add_zero]

theorem evalAtZero_ker :
    RingHom.ker (evalAtZero ell) = MvPolynomial.idealOfVars V48 (LocalIntegers ell) := by
  apply le_antisymm
  · intro p hp
    have hc : MvPolynomial.coeff 0 p = 0 := by
      simpa [evalAtZero_eq_coeff_zero] using (RingHom.mem_ker.mp hp)
    have hv := (sub_const_mem_variables ell) p
    simpa [hc] using hv
  · rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    simp [evalAtZero]

theorem residue_surjective : Function.Surjective (residue ell) := by
  intro z
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(a : (LocalIntegers ell)), by simp [residue_intCast]⟩

theorem residue_ker :
    RingHom.ker (residue ell) = IsLocalRing.maximalIdeal (LocalIntegers ell) := by
  letI : IsLocalHom (residue ell) :=
    IsLocalHom.of_surjective (residue ell) (residue_surjective ell)
  rw [← IsLocalRing.maximalIdeal_comap (residue ell)]
  simp

def markPolynomial : (P ell) →+* ZMod ell :=
  (residue ell).comp (evalAtZero ell)

theorem markPolynomial_surjective : Function.Surjective (markPolynomial ell) :=
  (residue_surjective ell).comp (by
    intro a
    exact ⟨MvPolynomial.C a, (evalAtZero_C ell) a⟩)

def markIdeal : Ideal (P ell) := RingHom.ker (markPolynomial ell)

theorem markIdeal_eq :
    (markIdeal ell) = MvPolynomial.idealOfVars V48 (LocalIntegers ell) ⊔
      Ideal.span {MvPolynomial.C (ell : LocalIntegers ell)} := by
  apply le_antisymm
  · intro p hp
    have hr : (evalAtZero ell) p ∈ RingHom.ker (residue ell) := by
      change (residue ell) ((evalAtZero ell) p) = 0
      exact RingHom.mem_ker.mp hp
    rw [residue_ker, MixedAdicCoefficientComparison.local_maximal ell,
      Ideal.mem_span_singleton] at hr
    obtain ⟨a, ha⟩ := hr
    have hv : p - MvPolynomial.C ((evalAtZero ell) p) ∈
        MvPolynomial.idealOfVars V48 (LocalIntegers ell) := by
      rw [← evalAtZero_ker]
      simp [evalAtZero]
    have hc : MvPolynomial.C ((evalAtZero ell) p) ∈
        Ideal.span {MvPolynomial.C (ell : LocalIntegers ell)} := by
      rw [ha, map_mul]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup.mpr ⟨_, hv, _, hc, by ring⟩
  · apply sup_le
    · rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change (markPolynomial ell) (MvPolynomial.X i) = 0
      simp [markPolynomial, evalAtZero]
    · rw [Ideal.span_singleton_le_iff_mem]
      change (markPolynomial ell) (MvPolynomial.C (ell : LocalIntegers ell)) = 0
      rw [markPolynomial, RingHom.comp_apply, evalAtZero_C, map_natCast]
      exact ZMod.natCast_self ell

theorem markIdeal_isMaximal : (markIdeal ell).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (markPolynomial ell) (markPolynomial_surjective ell)

theorem markIdeal_map_inclusion :
    (markIdeal ell).map (polyToSeries ell) =
      IsLocalRing.maximalIdeal (S ell) := by
  rw [markIdeal_eq, Ideal.map_sup, polynomialVariables_map,
    Ideal.map_span, Set.image_singleton]
  change Brent.Formal.mX V48 (LocalIntegers ell) ⊔
      Ideal.span {MvPowerSeries.C (ell : LocalIntegers ell)} =
    IsLocalRing.maximalIdeal (S ell)
  rw [MixedAdicCompleteness.maximalIdeal_eq (ell : LocalIntegers ell)
    (MixedAdicCoefficientComparison.local_maximal ell)]
  exact sup_comm

/-- The polynomial coordinate change used in the marked chart. -/
def centeredPolynomialEval (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    (P ell) →+* (P ell) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : (LocalIntegers ell) →+* (P ell))
    (fun x => MvPolynomial.C (q.coordinates x) + MvPolynomial.X x)

def centeredSeriesEval (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    (P ell) →+* (S ell) :=
  MvPolynomial.eval₂Hom (MvPowerSeries.C : (LocalIntegers ell) →+* (S ell))
    (fun x => MvPowerSeries.C (q.coordinates x) + MvPowerSeries.X x)

def centeredPolynomialEquation
    (q : Decomposition (LocalIntegers ell) Vertex Term48) (e : E48) :
    (P ell) :=
  (centeredPolynomialEval ell) q (equation (LocalIntegers ell) Vertex Term48 e.1 e.2.1 e.2.2)

/-- The inverse translation of the centered polynomial coordinates. -/
def uncenteredPolynomialEval (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    (P ell) →+* (P ell) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : (LocalIntegers ell) →+* (P ell))
    (fun x => MvPolynomial.C (-q.coordinates x) + MvPolynomial.X x)

theorem uncentered_comp_centered (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    ((uncenteredPolynomialEval ell) q).comp ((centeredPolynomialEval ell) q) =
      RingHom.id (P ell) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
  · intro x
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
    ring

theorem centered_comp_uncentered (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    ((centeredPolynomialEval ell) q).comp ((uncenteredPolynomialEval ell) q) =
      RingHom.id (P ell) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
  · intro x
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
    ring

def centeredPolynomialEquiv (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    (P ell) ≃+* (P ell) :=
  RingEquiv.ofBijective ((centeredPolynomialEval ell) q) ⟨
    (fun x y hxy => by
      have hh := congrArg ((uncenteredPolynomialEval ell) q) hxy
      have hleft (z : (P ell)) :
          (uncenteredPolynomialEval ell) q ((centeredPolynomialEval ell) q z) = z := by
        have := congrArg (fun f => f z) ((uncentered_comp_centered ell) q)
        simpa [RingHom.comp_apply] using this
      rw [hleft x, hleft y] at hh
      exact hh),
    (fun y => by
      refine ⟨(uncenteredPolynomialEval ell) q y, ?_⟩
      have := congrArg (fun f => f y) ((centered_comp_uncentered ell) q)
      simpa [RingHom.comp_apply] using this)⟩

def centeredPolynomialIdeal (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    Ideal (P ell) :=
  Ideal.span (Set.range ((centeredPolynomialEquation ell) q))

theorem centeredPolynomialEval_coe
    (q : Decomposition (LocalIntegers ell) Vertex Term48) (p : (P ell)) :
    (polyToSeries ell) ((centeredPolynomialEval ell) q p) =
        (centeredSeriesEval ell) q p := by
  have h :
      (polyToSeries ell).comp ((centeredPolynomialEval ell) q) =
          (centeredSeriesEval ell) q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [centeredPolynomialEval, centeredSeriesEval,
        polyToSeries]
    · intro x
      simp [centeredPolynomialEval, centeredSeriesEval,
        TruncatedPolynomialComparison.inclusion]
  exact DFunLike.congr_fun h p

theorem centeredPolynomialEquation_coe
    (q : Decomposition (LocalIntegers ell) Vertex Term48) (e : E48) :
    (polyToSeries ell) ((centeredPolynomialEquation ell) q e) =
        eqAt q e := by
  rw [centeredPolynomialEquation, centeredPolynomialEval_coe]
  rfl

theorem centeredPolynomialIdeal_eq_map (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    (centeredPolynomialIdeal ell) q =
      (Brent.brentIdeal (LocalIntegers ell) Vertex Term48).map ((centeredPolynomialEval ell) q) := by
  rw [centeredPolynomialIdeal, Brent.brentIdeal, Ideal.map_span, ← Set.range_comp]
  rfl

theorem centeredPolynomialIdeal_map
    (q : Decomposition (LocalIntegers ell) Vertex Term48) :
    ((centeredPolynomialIdeal ell) q).map (polyToSeries ell) = idealAt q := by
  rw [centeredPolynomialIdeal, idealAt, Ideal.map_span, ← Set.range_comp]
  congr 1
  funext e
  exact (centeredPolynomialEquation_coe ell) q e

theorem evalAtZero_centeredPolynomialEval
    (q : Decomposition (LocalIntegers ell) Vertex Term48) (p : (P ell)) :
    (evalAtZero ell) ((centeredPolynomialEval ell) q p) =
      MvPolynomial.eval q.coordinates p := by
  have h :
      (evalAtZero ell).comp ((centeredPolynomialEval ell) q) =
        MvPolynomial.eval q.coordinates := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAtZero, centeredPolynomialEval]
    · intro x
      simp [evalAtZero, centeredPolynomialEval]
  exact DFunLike.congr_fun h p


variable (hodd : ell ≠ 2)

theorem markPolynomial_comp_centeredPolynomialEval :
    (markPolynomial ell).comp ((centeredPolynomialEval ell) (localPoint ell hodd)) =
      (residue ell).comp (MvPolynomial.eval (localPoint ell hodd).coordinates) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [markPolynomial, evalAtZero, centeredPolynomialEval]
  · intro x
    simp [markPolynomial, evalAtZero, centeredPolynomialEval]

def originalMarkPolynomial : (P ell) →+* ZMod ell :=
  (residue ell).comp (MvPolynomial.eval (localPoint ell hodd).coordinates)

theorem originalMarkPolynomial_surjective :
    Function.Surjective (originalMarkPolynomial ell hodd) :=
  (residue_surjective ell).comp (by
    intro a
    exact ⟨MvPolynomial.C a, by simp [originalMarkPolynomial]⟩)

def originalMarkIdeal : Ideal (P ell) :=
  RingHom.ker (originalMarkPolynomial ell hodd)

theorem originalMarkIdeal_isMaximal : (originalMarkIdeal ell hodd).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (originalMarkPolynomial ell hodd)
    (originalMarkPolynomial_surjective ell hodd)

abbrev originalCoordinateRing :=
  (P ell) ⧸ Brent.brentIdeal (LocalIntegers ell) Vertex Term48

def originalCoordinateMarkHom : (originalCoordinateRing ell) →+* ZMod ell :=
  Ideal.Quotient.lift (Brent.brentIdeal (LocalIntegers ell) Vertex Term48)
    (originalMarkPolynomial ell hodd) (by
      apply Ideal.span_le.mpr
      rintro _ ⟨e, rfl⟩
      change (residue ell)
        (MvPolynomial.eval (localPoint ell hodd).coordinates
          (equation (LocalIntegers ell) Vertex Term48 e.1 e.2.1 e.2.2)) = 0
      rw [Brent.eval_equation, (localPoint_solves ell hodd) e.1 e.2.1 e.2.2, sub_self]
      simp)

/-- The marked homomorphism is the reduction of evaluation at the
original normalized decomposition, not a replacement closed point. -/
theorem originalCoordinateMarkHom_eq :
    originalCoordinateMarkHom ell hodd =
      (residue ell).comp (pointEvaluation (localPoint ell hodd)
        (localPoint_solves ell hodd)) := by
  apply RingHom.ext
  intro a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

theorem originalCoordinateMarkHom_surjective :
    Function.Surjective (originalCoordinateMarkHom ell hodd) := by
  intro z
  obtain ⟨p,hp⟩ := (originalMarkPolynomial_surjective ell hodd) z
  refine ⟨Ideal.Quotient.mk _ p, ?_⟩
  simp [originalCoordinateMarkHom, hp]

def originalCoordinateMarkIdeal : Ideal (originalCoordinateRing ell) :=
  RingHom.ker (originalCoordinateMarkHom ell hodd)

theorem originalCoordinateMarkIdeal_isMaximal :
    (originalCoordinateMarkIdeal ell hodd).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (originalCoordinateMarkHom ell hodd)
    (originalCoordinateMarkHom_surjective ell hodd)

theorem originalCoordinateMarkIdeal_comap :
    (originalCoordinateMarkIdeal ell hodd).comap
      (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48)) =
        (originalMarkIdeal ell hodd) := by
  rw [originalCoordinateMarkIdeal, ← RingHom.comap_ker]
  simp [originalCoordinateMarkHom]

theorem originalCoordinateMarkIdeal_eq_map :
    (originalCoordinateMarkIdeal ell hodd) =
      (originalMarkIdeal ell hodd).map
        (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48)) := by
  calc
    (originalCoordinateMarkIdeal ell hodd) =
        ((originalCoordinateMarkIdeal ell hodd).comap
          (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48))).map
          (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48)) := by
            symm
            exact Ideal.map_comap_of_surjective _
              Ideal.Quotient.mk_surjective (originalCoordinateMarkIdeal ell hodd)
    _ = (originalMarkIdeal ell hodd).map
          (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48)) := by
            rw [originalCoordinateMarkIdeal_comap]

theorem originalMarkIdeal_map_centered :
    (originalMarkIdeal ell hodd).map ((centeredPolynomialEval ell) (localPoint ell hodd)) = (markIdeal ell) := by
  have hcomap :
      (markIdeal ell).comap ((centeredPolynomialEval ell) (localPoint ell hodd)) = (originalMarkIdeal ell hodd) := by
    rw [markIdeal, originalMarkIdeal, ← RingHom.comap_ker,
      markPolynomial_comp_centeredPolynomialEval]
  calc
    (markIdeal ell) =
        ((markIdeal ell).comap ((centeredPolynomialEval ell) (localPoint ell hodd))).map
          ((centeredPolynomialEval ell) (localPoint ell hodd)) := by
            symm
            exact Ideal.map_comap_of_surjective _
              ((centeredPolynomialEquiv ell) (localPoint ell hodd)).surjective (markIdeal ell)
    _ = (originalMarkIdeal ell hodd).map ((centeredPolynomialEval ell) (localPoint ell hodd)) := by
          rw [hcomap]

theorem centeredPolynomialIdeal_le_markIdeal
    (hq : (localPoint ell hodd).Solves) :
    (centeredPolynomialIdeal ell) (localPoint ell hodd) ≤ (markIdeal ell) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e, rfl⟩
  have heval :
      (evalAtZero ell) ((centeredPolynomialEquation ell) (localPoint ell hodd) e) = 0 := by
    rw [centeredPolynomialEquation, evalAtZero_centeredPolynomialEval]
    rw [Brent.eval_equation]
    rw [hq e.1 e.2.1 e.2.2, sub_self]
  have hV : (centeredPolynomialEquation ell) (localPoint ell hodd) e ∈
      MvPolynomial.idealOfVars V48 (LocalIntegers ell) :=
    by rw [← evalAtZero_ker]; exact RingHom.mem_ker.mpr heval
  rw [markIdeal_eq]
  exact le_sup_left hV

abbrev IntegralCoordinateRing :=
  (P ell) ⧸ (centeredPolynomialIdeal ell) (localPoint ell hodd)

def coordinateMarkHom : (IntegralCoordinateRing ell hodd) →+* ZMod ell :=
  Ideal.Quotient.lift ((centeredPolynomialIdeal ell) (localPoint ell hodd))
    (markPolynomial ell) (fun _ h =>
      RingHom.mem_ker.mp
        ((centeredPolynomialIdeal_le_markIdeal ell hodd) (localPoint_solves ell hodd) h))

theorem coordinateMarkHom_surjective :
    Function.Surjective (coordinateMarkHom ell hodd) := by
  intro z
  obtain ⟨p,hp⟩ := (markPolynomial_surjective ell) z
  refine ⟨Ideal.Quotient.mk _ p, ?_⟩
  simp [coordinateMarkHom, hp]

def coordinateMarkIdeal : Ideal (IntegralCoordinateRing ell hodd) :=
  RingHom.ker (coordinateMarkHom ell hodd)

theorem coordinateMarkIdeal_isMaximal : (coordinateMarkIdeal ell hodd).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (coordinateMarkHom ell hodd) (coordinateMarkHom_surjective ell hodd)

local instance coordinateMarkIdeal_isMaximal_inst : (coordinateMarkIdeal ell hodd).IsMaximal :=
  (coordinateMarkIdeal_isMaximal ell hodd)

theorem coordinateMarkIdeal_comap :
    (coordinateMarkIdeal ell hodd).comap
      (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))) = (markIdeal ell) := by
  rw [coordinateMarkIdeal, ← RingHom.comap_ker]
  simp [coordinateMarkHom]

theorem coordinateMarkIdeal_eq_map :
    (coordinateMarkIdeal ell hodd) =
      (markIdeal ell).map (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))) := by
  calc
    (coordinateMarkIdeal ell hodd) =
        ((coordinateMarkIdeal ell hodd).comap
          (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd)))).map
          (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))) := by
            symm
            exact Ideal.map_comap_of_surjective _
              Ideal.Quotient.mk_surjective (coordinateMarkIdeal ell hodd)
    _ = (markIdeal ell).map
          (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))) := by
            rw [coordinateMarkIdeal_comap]

def originalToCentered :
    (originalCoordinateRing ell) ≃+* (IntegralCoordinateRing ell hodd) :=
  CofinalFiltration.quotientEquivOfRingEquiv
    ((centeredPolynomialEquiv ell) (localPoint ell hodd))
    (Brent.brentIdeal (LocalIntegers ell) Vertex Term48)
    ((centeredPolynomialIdeal ell) (localPoint ell hodd))
    ((centeredPolynomialIdeal_eq_map ell) (localPoint ell hodd))

theorem originalToCentered_mk (p : (P ell)) :
    (originalToCentered ell hodd) (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ ((centeredPolynomialEval ell) (localPoint ell hodd) p) := by
  rfl

theorem originalToCentered_markIdeal :
    (originalCoordinateMarkIdeal ell hodd).map (originalToCentered ell hodd).toRingHom =
      (coordinateMarkIdeal ell hodd) := by
  have hcomp :
      (originalToCentered ell hodd).toRingHom.comp
        (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48)) =
      (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))).comp
        ((centeredPolynomialEval ell) (localPoint ell hodd)) := by
    apply RingHom.ext
    intro p
    simp [originalToCentered_mk]
  calc
    (originalCoordinateMarkIdeal ell hodd).map (originalToCentered ell hodd).toRingHom =
        ((originalMarkIdeal ell hodd).map
          (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48))).map
            (originalToCentered ell hodd).toRingHom := by
              rw [originalCoordinateMarkIdeal_eq_map]
    _ = (originalMarkIdeal ell hodd).map
          ((originalToCentered ell hodd).toRingHom.comp
            (Ideal.Quotient.mk (Brent.brentIdeal (LocalIntegers ell) Vertex Term48))) := by
              rw [Ideal.map_map]
    _ = (originalMarkIdeal ell hodd).map
          ((Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))).comp
            ((centeredPolynomialEval ell) (localPoint ell hodd))) := by
              rw [hcomp]
    _ = ((originalMarkIdeal ell hodd).map ((centeredPolynomialEval ell) (localPoint ell hodd))).map
          (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))) := by
              rw [← Ideal.map_map]
    _ = (coordinateMarkIdeal ell hodd) := by
              rw [originalMarkIdeal_map_centered, coordinateMarkIdeal_eq_map]

def seriesResidue : (S ell) →+* ZMod ell :=
  (residue ell).comp MvPowerSeries.constantCoeff

theorem idealAt_le_seriesResidue_ker :
    idealAt (localPoint ell hodd) ≤ RingHom.ker (seriesResidue ell) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e, rfl⟩
  change (residue ell) (MvPowerSeries.constantCoeff (eqAt (localPoint ell hodd) e)) = 0
  rw [constantCoeff_eqAt (localPoint_solves ell hodd) e]
  simp

def centeredResidue : AhatAt (localPoint ell hodd) →+* ZMod ell :=
  Ideal.Quotient.lift (idealAt (localPoint ell hodd)) (seriesResidue ell)
    (fun _ h => (idealAt_le_seriesResidue_ker ell hodd) h)

theorem centeredResidue_surjective : Function.Surjective (centeredResidue ell hodd) := by
  intro z
  obtain ⟨a, ha⟩ := (residue_surjective ell) z
  refine ⟨Ideal.Quotient.mk _ (MvPowerSeries.C a), ?_⟩
  simp [centeredResidue, seriesResidue, ha]

/-- The completion of the actual centered formal quotient at its mixed
maximal ideal is the 151-variable p-adic series ring. This uses the
unit-minor integral chart, then the genuine mixed-adic completion
comparison; it does not identify local integers with p-adic integers. -/
local instance centeredFormalNontrivial : Nontrivial (AhatAt (localPoint ell hodd)) := by
  obtain ⟨a, ha⟩ := (centeredResidue_surjective ell hodd) 1
  refine nontrivial_of_ne a 0 ?_
  intro hz
  rw [hz, map_zero] at ha
  exact zero_ne_one ha

theorem centeredFormalMaximalIdeal_eq :
    IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd)) =
      (IsLocalRing.maximalIdeal (S ell)).map
        (Ideal.Quotient.mk (idealAt (localPoint ell hodd))) := by
  letI : IsLocalHom (Ideal.Quotient.mk (idealAt (localPoint ell hodd))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  exact (IsLocalRing.map_maximalIdeal_of_surjective
    (Ideal.Quotient.mk (idealAt (localPoint ell hodd))) Ideal.Quotient.mk_surjective).symm

def centeredK (n : Nat) : Ideal (P ell) :=
  (centeredPolynomialIdeal ell) (localPoint ell hodd) ⊔ (markIdeal ell)^n

theorem variables_le_markIdeal :
    MvPolynomial.idealOfVars V48 (LocalIntegers ell) ≤ (markIdeal ell) := by
  rw [markIdeal_eq]
  exact le_sup_left

theorem seriesVariables_le_maximal :
    Brent.Formal.mX V48 (LocalIntegers ell) ≤
      IsLocalRing.maximalIdeal (S ell) := by
  rw [← polynomialVariables_map, ← markIdeal_map_inclusion]
  exact Ideal.map_mono (variables_le_markIdeal ell)

theorem centeredK_antitone : Antitone (centeredK ell hodd) := by
  intro m n h
  unfold centeredK
  exact sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

theorem centeredK_polynomialIdeal (n : Nat) :
    TruncatedPolynomialComparison.polynomialIdealOf (centeredK ell hodd) n =
      (centeredPolynomialIdeal ell) (localPoint ell hodd) ⊔ (markIdeal ell)^n := by
  unfold TruncatedPolynomialComparison.polynomialIdealOf centeredK
  exact sup_eq_left.mpr
    ((Ideal.pow_right_mono (variables_le_markIdeal ell) n).trans le_sup_right)

theorem centeredK_seriesIdeal (n : Nat) :
    TruncatedPolynomialComparison.seriesIdealOf (centeredK ell hodd) n =
      idealAt (localPoint ell hodd) ⊔
        (IsLocalRing.maximalIdeal (S ell))^n := by
  rw [TruncatedPolynomialComparison.seriesIdealOf, centeredK,
    Ideal.map_sup, Ideal.map_pow, centeredPolynomialIdeal_map,
    markIdeal_map_inclusion]
  have hpow : (Brent.Formal.mX V48 (LocalIntegers ell))^n ≤
      (IsLocalRing.maximalIdeal (S ell))^n :=
    Ideal.pow_right_mono (seriesVariables_le_maximal ell) n
  exact sup_eq_left.mpr (le_sup_of_le_right hpow)

def centeredFormalFiniteEquiv (n : Nat) :
    ((IntegralCoordinateRing ell hodd) ⧸ (coordinateMarkIdeal ell hodd)^n) ≃+*
      (AhatAt (localPoint ell hodd) ⧸
        (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd)))^n) := by
  have hC :
      (coordinateMarkIdeal ell hodd)^n =
        ((markIdeal ell)^n).map
          (Ideal.Quotient.mk ((centeredPolynomialIdeal ell) (localPoint ell hodd))) := by
    rw [coordinateMarkIdeal_eq_map, Ideal.map_pow]
  have hQ :
      (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd)))^n =
        ((IsLocalRing.maximalIdeal (S ell))^n).map
          (Ideal.Quotient.mk (idealAt (localPoint ell hodd))) := by
    rw [centeredFormalMaximalIdeal_eq, Ideal.map_pow]
  have hpoly := (centeredK_polynomialIdeal ell hodd) n
  have hseries := (centeredK_seriesIdeal ell hodd) n
  exact
    (Ideal.quotEquivOfEq hC).trans
      ((DoubleQuot.quotQuotEquivQuotSup
        ((centeredPolynomialIdeal ell) (localPoint ell hodd)) ((markIdeal ell)^n)).trans
        ((Ideal.quotEquivOfEq hpoly.symm).trans
          ((TruncatedPolynomialComparison.finiteEquivOf (centeredK ell hodd) n).symm.trans
            ((Ideal.quotEquivOfEq hseries).trans
              ((DoubleQuot.quotQuotEquivQuotSup
                (idealAt (localPoint ell hodd))
                ((IsLocalRing.maximalIdeal (S ell))^n)).symm.trans
                  (Ideal.quotEquivOfEq hQ).symm)))))

/-- The completion of the actual centered formal quotient at its mixed
maximal ideal is the 151-variable p-adic series ring. This uses the
unconditional integral chart, then the genuine mixed-adic completion
comparison; it does not identify local integers with p-adic integers. -/
theorem centeredFormalMaximalCompletion
    (hmodel : Nonempty (AhatAt (localPoint ell hodd) ≃+*
      MvPowerSeries (Fin 151) (LocalIntegers ell))) :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd)))
        (AhatAt (localPoint ell hodd)) ≃+*
        MvPowerSeries (Fin 151) (PadicInt ell)) := by
  letI : Nontrivial (AhatAt (localPoint ell hodd)) := (centeredFormalNontrivial ell hodd)
  let e : AhatAt (localPoint ell hodd) ≃+*
      MvPowerSeries (Fin 151) (LocalIntegers ell) :=
    Classical.choice hmodel
  letI : IsLocalHom e.toRingHom :=
    IsLocalHom.of_surjective e.toRingHom e.surjective
  letI : IsLocalHom e.symm.toRingHom :=
    IsLocalHom.of_surjective e.symm.toRingHom e.symm.surjective
  have hmax :
      (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd))).map e.toRingHom =
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin 151) (LocalIntegers ell)) :=
    IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
  let eComp := CofinalFiltration.completionEquivOfRingEquiv e
    (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd)))
    (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 151) (LocalIntegers ell))) hmax
  exact ⟨eComp.trans
    (MixedAdicCoefficientComparison.completionEquiv (σ:=Fin 151) ell)⟩

abbrev IntegralMarkedLocalRing :=
  Localization.AtPrime (coordinateMarkIdeal ell hodd)

def integralLocalFiltration :
    CofinalFiltration (IsLocalRing.maximalIdeal (IntegralMarkedLocalRing ell hodd)) where
  level n := ((coordinateMarkIdeal ell hodd)^n).map
    (algebraMap (IntegralCoordinateRing ell hodd) (IntegralMarkedLocalRing ell hodd))
  decreasing := fun m n h =>
    Ideal.map_mono (Ideal.pow_le_pow_right h)
  lower n := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega))
  upper n := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    rfl

def coordinateFiltration :
    CofinalFiltration (coordinateMarkIdeal ell hodd) :=
  CofinalFiltration.powers (coordinateMarkIdeal ell hodd)

def localFiniteEquiv (n : Nat) :
    ((IntegralMarkedLocalRing ell hodd) ⧸ ((integralLocalFiltration ell hodd)).level n) ≃+*
      ((IntegralCoordinateRing ell hodd) ⧸ (coordinateMarkIdeal ell hodd)^n) := by
  letI : (coordinateMarkIdeal ell hodd).IsMaximal := (coordinateMarkIdeal_isMaximal ell hodd)
  exact FiniteLocalizationComparison.quotientEquiv (coordinateMarkIdeal ell hodd)
    ((coordinateMarkIdeal ell hodd)^n) (by exact le_rfl)

theorem localFiniteEquiv_compatible :
    CofinalFiltration.Compatible (integralLocalFiltration ell hodd) (coordinateFiltration ell hodd)
      (localFiniteEquiv ell hodd) := by
  letI : (coordinateMarkIdeal ell hodd).IsMaximal := (coordinateMarkIdeal_isMaximal ell hodd)
  intro m n h z
  exact RingHom.congr_fun
    (FiniteLocalizationComparison.quotientEquiv_compatible
      (coordinateMarkIdeal ell hodd) ((coordinateMarkIdeal ell hodd)^n) (by exact le_rfl)
      ((coordinateMarkIdeal ell hodd)^m) (by exact le_rfl)
      (Ideal.pow_le_pow_right h)) z

@[simp] theorem centeredFormalFiniteEquiv_mk (n : Nat)
    (p : (P ell)) :
    (centeredFormalFiniteEquiv ell hodd) n
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p)) =
        Ideal.Quotient.mk _
          (Ideal.Quotient.mk _ ((polyToSeries ell) p)) := by
  unfold centeredFormalFiniteEquiv
  simp only [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    DoubleQuot.quotQuotEquivQuotSup_quotQuotMk,
    TruncatedPolynomialComparison.finiteEquivOf_symm_mk,
    DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk] <;> rfl

theorem centeredFormalFiniteEquiv_compatible :
    CofinalFiltration.Compatible (coordinateFiltration ell hodd)
      (CofinalFiltration.powers
        (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd))))
      (centeredFormalFiniteEquiv ell hodd) := by
  intro m n h z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [centeredFormalFiniteEquiv_mk]

/-- Once the finite centered comparison is known to commute with
the truncation maps, localization and the polynomial/formal comparison
give the completion of the actual marked polynomial local ring. -/
theorem actualMarkedLocalCompletion_of_compatibility
    (hmodel : Nonempty (AhatAt (localPoint ell hodd) ≃+*
      MvPowerSeries (Fin 151) (LocalIntegers ell)))
    (hcompat :
      CofinalFiltration.Compatible (coordinateFiltration ell hodd)
        (CofinalFiltration.powers
          (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd))))
        (centeredFormalFiniteEquiv ell hodd)) :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal (IntegralMarkedLocalRing ell hodd))
        (IntegralMarkedLocalRing ell hodd) ≃+*
        MvPowerSeries (Fin 151) (PadicInt ell)) := by
  let e (n : Nat) := ((localFiniteEquiv ell hodd) n).trans ((centeredFormalFiniteEquiv ell hodd) n)
  have he :
      CofinalFiltration.Compatible (integralLocalFiltration ell hodd)
        (CofinalFiltration.powers
          (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd)))) e :=
    CofinalFiltration.Compatible.trans (integralLocalFiltration ell hodd) (coordinateFiltration ell hodd)
      (CofinalFiltration.powers
        (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd))))
      (localFiniteEquiv ell hodd) (centeredFormalFiniteEquiv ell hodd) (localFiniteEquiv_compatible ell hodd) hcompat
  let eComp := CofinalFiltration.completionEquiv (integralLocalFiltration ell hodd)
    (CofinalFiltration.powers
      (IsLocalRing.maximalIdeal (AhatAt (localPoint ell hodd)))) e he
  exact ⟨eComp.trans (Classical.choice (centeredFormalMaximalCompletion ell hodd hmodel))⟩

/-- The actual marked integral Brent local ring has completed
local ring Z_p[[X₁,…,X₁₅₁]] under the stated chart premise. -/
theorem actualMarkedLocalCompletion
    (hmodel : Nonempty (AhatAt (localPoint ell hodd) ≃+*
      MvPowerSeries (Fin 151) (LocalIntegers ell))) :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal (IntegralMarkedLocalRing ell hodd))
        (IntegralMarkedLocalRing ell hodd) ≃+*
        MvPowerSeries (Fin 151) (PadicInt ell)) :=
  (actualMarkedLocalCompletion_of_compatibility ell hodd hmodel) (centeredFormalFiniteEquiv_compatible ell hodd)

/-- The original and centered coordinate marks agree under the explicit
translation, before localization or completion. -/
theorem originalToCentered_residue :
    (coordinateMarkHom ell hodd).comp (originalToCentered ell hodd).toRingHom =
      (originalCoordinateMarkHom ell hodd) := by
  apply RingHom.ext
  intro z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  change (coordinateMarkHom ell hodd) ((originalToCentered ell hodd) (Ideal.Quotient.mk _ r)) =
    (originalCoordinateMarkHom ell hodd) (Ideal.Quotient.mk _ r)
  rw [originalToCentered_mk]
  change (markPolynomial ell) ((centeredPolynomialEval ell) (localPoint ell hodd) r) =
    (originalMarkPolynomial ell hodd) r
  exact RingHom.congr_fun (markPolynomial_comp_centeredPolynomialEval ell hodd) r

local instance originalCoordinateMarkIdeal_isMaximal_inst :
    (originalCoordinateMarkIdeal ell hodd).IsMaximal :=
  (originalCoordinateMarkIdeal_isMaximal ell hodd)

/-- The marked localization of the original, uncentered Brent quotient
over the local integers. -/
abbrev OriginalMarkedLocalRing := Localization.AtPrime (originalCoordinateMarkIdeal ell hodd)

/-- Localization respects the explicit coordinate translation and its
residue mark. This identifies the original local ring, not just its
centered presentation. -/
def originalToCenteredLocal :
    (OriginalMarkedLocalRing ell hodd) ≃+* (IntegralMarkedLocalRing ell hodd) := by
  apply IsLocalization.ringEquivOfRingEquiv
    (M := (originalCoordinateMarkIdeal ell hodd).primeCompl)
    (T := (coordinateMarkIdeal ell hodd).primeCompl)
    (OriginalMarkedLocalRing ell hodd) (IntegralMarkedLocalRing ell hodd) (originalToCentered ell hodd)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (coordinateMarkHom ell hodd) ((originalToCentered ell hodd) x) ≠ 0
    change (originalCoordinateMarkHom ell hodd) x ≠ 0 at hx
    have he : (coordinateMarkHom ell hodd) ((originalToCentered ell hodd) x) =
        (originalCoordinateMarkHom ell hodd) x := RingHom.congr_fun (originalToCentered_residue ell hodd) x
    rwa [he]
  · intro hy
    refine ⟨(originalToCentered ell hodd).symm y, ?_, (originalToCentered ell hodd).apply_symm_apply y⟩
    change (originalCoordinateMarkHom ell hodd) ((originalToCentered ell hodd).symm y) ≠ 0
    change (coordinateMarkHom ell hodd) y ≠ 0 at hy
    have he : (coordinateMarkHom ell hodd) ((originalToCentered ell hodd) ((originalToCentered ell hodd).symm y)) =
        (originalCoordinateMarkHom ell hodd) ((originalToCentered ell hodd).symm y) :=
      RingHom.congr_fun (originalToCentered_residue ell hodd) ((originalToCentered ell hodd).symm y)
    rw [RingEquiv.apply_symm_apply] at he
    rwa [← he]

/-- The actual completed local ring of the uncentered integral Brent
scheme at the original marked solution is the 151-variable p-adic
series ring. -/
theorem originalMarkedLocalCompletion
    (hmodel : Nonempty (AhatAt (localPoint ell hodd) ≃+*
      MvPowerSeries (Fin 151) (LocalIntegers ell))) :
    Nonempty
      (AdicCompletion (IsLocalRing.maximalIdeal (OriginalMarkedLocalRing ell hodd))
        (OriginalMarkedLocalRing ell hodd) ≃+*
        MvPowerSeries (Fin 151) (PadicInt ell)) := by
  let e := (originalToCenteredLocal ell hodd)
  have hm : (IsLocalRing.maximalIdeal (OriginalMarkedLocalRing ell hodd)).map e.toRingHom =
      IsLocalRing.maximalIdeal (IntegralMarkedLocalRing ell hodd) :=
    IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
  exact ⟨(CofinalFiltration.completionEquivOfRingEquiv e
    (IsLocalRing.maximalIdeal (OriginalMarkedLocalRing ell hodd))
    (IsLocalRing.maximalIdeal (IntegralMarkedLocalRing ell hodd)) hm).trans
      (Classical.choice (actualMarkedLocalCompletion ell hodd hmodel))⟩



/-- The arithmetic premise is on the actual scaled integer Jacobian,
not on an independently chosen invertible matrix. -/
theorem odd_prime_original_completion
    (col : Fin 2153 → V48) (eqn : Fin 2153 → E48)
    (hc : Function.Injective col)
    (hu : ¬ (ell : Int) ∣ (JInt.submatrix eqn col).det) :
    Nonempty (AdicCompletion
      (IsLocalRing.maximalIdeal (OriginalMarkedLocalRing ell hodd))
      (OriginalMarkedLocalRing ell hodd) ≃+*
      MvPowerSeries (Fin 151) (PadicInt ell)) :=
  originalMarkedLocalCompletion ell hodd
    (odd_prime_models ell hodd col eqn hc hu).1

/-- The marked solution on the actual special fibre. -/
def specialPoint : Decomposition (ZMod ell) Vertex Term48 :=
  (localPoint ell hodd).map (residue ell)

theorem specialPoint_solves : (specialPoint ell hodd).Solves :=
  Decomposition.solves_map (residue ell) (localPoint_solves ell hodd)

theorem odd_prime_original_special_completion
    (col : Fin 2153 → V48) (eqn : Fin 2153 → E48)
    (hc : Function.Injective col)
    (hu : ¬ (ell : Int) ∣ (JInt.submatrix eqn col).det) :
    Nonempty (PointCompletion (specialPoint ell hodd) (specialPoint_solves ell hodd) ≃+*
      MvPowerSeries (Fin 151) (ZMod ell)) :=
  FieldLocalCompletion.pointCompletion_model (specialPoint ell hodd)
    (specialPoint_solves ell hodd) 151
    (odd_prime_models ell hodd col eqn hc hu).2.1


/-- The topology on the target is the full mixed maximal-adic topology. -/
theorem padic_maximal_eq_mixed :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin 151) (PadicInt ell)) =
      MixedAdicCompleteness.mixedIdeal (σ:=Fin 151) (ell : PadicInt ell) :=
  MixedAdicCompleteness.maximalIdeal_eq _ PadicInt.maximalIdeal_eq_span_p

/-- Both original completed local rings under one identical arithmetic
premise. Neither conclusion identifies the uncompleted local integers
with their p-adic completion. -/
theorem odd_prime_original_models
    (col : Fin 2153 → V48) (eqn : Fin 2153 → E48)
    (hc : Function.Injective col)
    (hu : ¬ (ell : Int) ∣ (JInt.submatrix eqn col).det) :
    Nonempty (AdicCompletion
      (IsLocalRing.maximalIdeal (OriginalMarkedLocalRing ell hodd))
      (OriginalMarkedLocalRing ell hodd) ≃+*
      MvPowerSeries (Fin 151) (PadicInt ell)) ∧
    Nonempty (PointCompletion (specialPoint ell hodd)
      (specialPoint_solves ell hodd) ≃+* MvPowerSeries (Fin 151) (ZMod ell)) :=
  ⟨odd_prime_original_completion ell hodd col eqn hc hu,
    odd_prime_original_special_completion ell hodd col eqn hc hu⟩

/-- A single nonzero selected integer minor, already known to be
a unit at three, certifies the same conditional result at every odd
prime not dividing its determinant. This does not assert the absence
of exceptional primes. -/
theorem exists_fixed_admissibility_minor :
    ∃ (col : Fin 2153 → V48) (eqn : Fin 2153 → E48),
      Function.Injective col ∧
      (JInt.submatrix eqn col).det ≠ 0 ∧
      ¬ (3 : Int) ∣ (JInt.submatrix eqn col).det := by
  obtain ⟨eqn,col,_,hc,hu⟩ := exists_integral_minor
  refine ⟨col,eqn,hc,?_,hu⟩
  intro h
  rw [h] at hu
  exact hu (dvd_zero _)


end
end Brent.Paper2.OddPrimeLocalCompletion

#print axioms Brent.Paper2.OddPrimeLocalCompletion.odd_prime_original_completion
#print axioms Brent.Paper2.OddPrimeLocalCompletion.odd_prime_original_special_completion

#print axioms Brent.Paper2.OddPrimeLocalCompletion.odd_prime_original_models
#print axioms Brent.Paper2.OddPrimeLocalCompletion.exists_fixed_admissibility_minor
#print axioms Brent.Paper2.OddPrimeLocalCompletion.originalCoordinateMarkHom_eq
