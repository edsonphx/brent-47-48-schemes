import Brent.Paper2.RestrictedTangents.External.Data
import Brent.Differential

/-! Coefficient-level soundness for the affine witness. Unlike a sampled
certificate, a zero polynomial here proves the exact differential identity
at every parameter in every coefficient ring. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

def rawPoint {K : Type*} [CommRing K] (t : K) :
    Decomposition K (Fin 4) (Fin 48) where
  u s a := eval t (Lwh.family.u a s)
  v s a := eval t (Lwh.family.v a s)
  w s a := eval t (Lwh.family.w a s)

def differentialResidual (a b c : Entry) : Coeffs :=
  Brent.Paper2.Early.RationalFamilies.add
    (Brent.Paper2.Early.RationalFamilies.contract 48 (fun s => coeff s 0 a) (Lwh.family.v b) (Lwh.family.w c))
    (Brent.Paper2.Early.RationalFamilies.add
      (Brent.Paper2.Early.RationalFamilies.contract 48 (Lwh.family.u a) (fun s => coeff s 1 b) (Lwh.family.w c))
      (Brent.Paper2.Early.RationalFamilies.contract 48 (Lwh.family.u a) (Lwh.family.v b) (fun s => coeff s 2 c)))

def differentialCheck (a b c : Entry) : Bool :=
  zeroCoeffs (differentialResidual a b c)

theorem differentialResidual_eval {K : Type*} [CommRing K] (t : K)
    (a b c : Entry) :
    eval t (differentialResidual a b c) =
      (rawPoint t).jacobianEntry (variation t) a b c := by
  simp only [differentialResidual, eval_add, eval_contract, Decomposition.jacobianEntry,
    rawPoint, variation, Finset.sum_add_distrib, add_assoc]

theorem raw_tangent_of_checks {K : Type*} [CommRing K] (t : K)
    (hc : ∀ a b c, differentialCheck a b c = true) (a b c : Entry) :
    (rawPoint t).jacobianEntry (variation t) a b c = 0 := by
  rw [← differentialResidual_eval]
  exact eval_zero t _ (hc a b c)

theorem raw_tangent_scale {K : Type*} [Field K] (t : K)
    (hd : eval t Lwh.family.den ≠ 0) (a b c : Entry) :
    (rawPoint t).jacobianEntry (variation t) a b c =
      (eval t Lwh.family.den)^2 *
        (point Lwh.family t).jacobianEntry (variation t) a b c := by
  unfold Decomposition.jacobianEntry
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [rawPoint, point]
  field_simp [hd] <;> ring

theorem normalized_tangent_of_checks {K : Type*} [Field K] (t : K)
    (hd : eval t Lwh.family.den ≠ 0)
    (hc : ∀ a b c, differentialCheck a b c = true) (a b c : Entry) :
    (point Lwh.family t).jacobianEntry (variation t) a b c = 0 := by
  have h := raw_tangent_of_checks t hc a b c
  rw [raw_tangent_scale t hd a b c] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hd)

def Moves {K : Type*} [CommRing K]
    (d : Decomposition K (Fin 4) (Fin 48)) (s : Fin 48) : Prop :=
  ∃ a : Entry, d.u s a ≠ 0 ∨ d.v s a ≠ 0 ∨ d.w s a ≠ 0

instance {K : Type*} [CommRing K] [DecidableEq K]
    (d : Decomposition K (Fin 4) (Fin 48)) (s : Fin 48) : Decidable (Moves d s) :=
  inferInstanceAs (Decidable (∃ a : Entry, d.u s a ≠ 0 ∨ d.v s a ≠ 0 ∨ d.w s a ≠ 0))

def externalSupport {K : Type*} [CommRing K] [DecidableEq K]
    (d : Decomposition K (Fin 4) (Fin 48)) : Finset (Fin 48) :=
  Finset.univ.filter (fun s => s ∉ core ∧ Moves d s)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem active_card : activeExternal.card = 16 := by decide +kernel

theorem outside_coefficients :
    ∀ (s : Fin 48) (m : Fin 3) (a : Entry),
      s ∉ core → s ∉ activeExternal → coeff s m a = [] := by
  decide +kernel

theorem support_subset {K : Type*} [CommRing K] [DecidableEq K] (t : K) :
    externalSupport (variation t) ⊆ activeExternal := by
  intro s hs
  have h : s ∉ core ∧ Moves (variation t) s := (Finset.mem_filter.mp hs).2
  by_contra hn
  obtain ⟨a, ha⟩ := h.2
  have h0 := outside_coefficients s 0 a h.1 hn
  have h1 := outside_coefficients s 1 a h.1 hn
  have h2 := outside_coefficients s 2 a h.1 hn
  simpa [variation, h0, h1, h2, eval] using ha

theorem support_two :
    externalSupport (variation (2 : Rat)) = activeExternal := by
  decide +kernel

theorem support_quarter :
    externalSupport (variation (1/4 : Rat)) = activeExternal := by
  decide +kernel

theorem support_two_card : (externalSupport (variation (2 : Rat))).card = 16 := by
  rw [support_two, active_card]

theorem support_quarter_card :
    (externalSupport (variation (1/4 : Rat))).card = 16 := by
  rw [support_quarter, active_card]

end Brent.Paper2.RestrictedTangents.External
