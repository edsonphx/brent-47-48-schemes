import Brent.Paper2.Residual.GradedSpectralCoordinates
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The original cyclic commutator recovery certificates.

The trace moments recover a commutator supported in the zeroth column.
The anti-centralizer argument recovers a matrix from its zeroth row.
Both use the unchanged original Krylov matrix and its unit hypothesis;
no physical vanishing or square-commutation premise is inferred.
-/
namespace Brent.Paper2.Nonlinear.MarkedDefectClosure
open scoped BigOperators
open Brent.Paper2.Residual.RelativeSpectralCoordinates (krylov)
noncomputable section

section Trace
variable {F : Type*} [CommRing F]
local notation "Mat" => Matrix (Fin 8) (Fin 8) F

/-- All moments vanish for a commutator, not just its ordinary trace. -/
theorem trace_moment (G T : Mat) (n : Nat) :
    Matrix.trace (G^n*(G*T-T*G))=0 := by
  rw [Matrix.mul_sub,Matrix.trace_sub,sub_eq_zero]
  calc
    Matrix.trace (G^n*(G*T)) = Matrix.trace ((G^n*G)*T) := by rw [mul_assoc]
    _ = Matrix.trace ((G*G^n)*T) := by rw [((Commute.refl G).pow_left n).eq]
    _ = Matrix.trace (G*(G^n*T)) := by rw [mul_assoc]
    _ = Matrix.trace ((G^n*T)*G) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (G^n*(T*G)) := by rw [mul_assoc]

/-- A commutator supported in the zeroth column must vanish if the
zeroth row of the generator is cyclic. Unlike square-row recovery,
this uses neither commutation with the square nor a second cyclic
vector. It applies to the ordinary commutator itself. -/
theorem commute_of_other_columns (G T : Mat) (hu : IsUnit (krylov G))
    (hc : ∀ i j : Fin 8, j≠0 → (G*T-T*G) i j=0) :
    Commute G T := by
  let D := G*T-T*G
  have hz (n : Nat) (i j : Fin 8) (hj : j≠0) : (G^n*D) i j=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [show D k j=0 from hc k j hj,mul_zero]
  have hm (n : Nat) : (G^n*D) 0 0=0 := by
    have ht : Matrix.trace (G^n*D)=0 := trace_moment G T n
    have he : Matrix.trace (G^n*D)=(G^n*D) 0 0 := by
      unfold Matrix.trace
      apply Finset.sum_eq_single 0
      · intro i _ hi
        exact hz n i i hi
      · simp
    rw [he] at ht
    exact ht
  have hk : krylov G*D=0 := by
    ext i j
    change (G^i.val*D) 0 j=0
    by_cases hj : j=0
    · subst j
      exact hm i.val
    · exact hz i.val 0 j hj
  have h : D=0 := hu.mul_left_cancel (by simpa only [mul_zero] using hk)
  exact sub_eq_zero.mp h

end Trace

end
end Brent.Paper2.Nonlinear.MarkedDefectClosure

namespace Brent.Paper2.Nonlinear.MarkedCyclicClosure
open scoped BigOperators
open Brent.Paper2.Residual.RelativeSpectralCoordinates
noncomputable section

section General
variable {F : Type*} [CommRing F]
local notation "Mat" => Matrix (Fin 8) (Fin 8) F

/-- A cyclic row also detects an anti-centralizer element. Unlike
ordinary cyclic-row recovery, the generator anticommutes with D. -/
theorem anti_centralizer_row_zero (G D : Mat)
    (hu : IsUnit (krylov G)) (ha : G*D= -(D*G))
    (hr : ∀ j : Fin 8, D 0 j=0) : D=0 := by
  have hpow (n : Nat) : ∀ j : Fin 8, (G^n*D) 0 j=0 := by
    induction n with
    | zero => simpa using hr
    | succ n ih =>
      intro j
      have he : G^(n+1)*D= -((G^n*D)*G) := by
        rw [pow_succ,mul_assoc,ha,mul_neg,← mul_assoc]
      rw [he,Matrix.neg_apply,Matrix.mul_apply]
      simp [ih]
  have hk : krylov G*D=0 := by
    ext i j
    change (G^i.val*D) 0 j=0
    exact hpow i.val j
  exact hu.mul_left_cancel (by simpa only [mul_zero] using hk)

/-- If the square commutes, the ordinary commutator anticommutes.
No semisimplicity, diagonalizability or invertibility of G is used. -/
theorem commute_of_square_row (G T : Mat)
    (hu : IsUnit (krylov G)) (hs : Commute (G^2) T)
    (hr : ∀ j : Fin 8, (G*T-T*G) 0 j=0) :
    Commute G T := by
  let D := G*T-T*G
  have ha : G*D= -(D*G) := by
    have he : G*G*T=T*(G*G) := by
      simpa only [pow_two] using hs.eq
    dsimp [D]
    calc
      G*(G*T-T*G) = G*G*T-G*T*G := by noncomm_ring
      _ = T*(G*G)-G*T*G := by rw [he]
      _ = -((G*T-T*G)*G) := by noncomm_ring
  exact sub_eq_zero.mp (anti_centralizer_row_zero G D hu ha hr)

theorem commute_of_square_graded_row (G T : Mat) (e : Fin 2)
    (hu : IsUnit (krylov G)) (hg : Graded e.val (G*T-T*G))
    (hs : Commute (G^2) T) (hr : rowData (G*T-T*G) e=0) :
    Commute G T :=
  commute_of_square_row G T hu hs
    (row_zero_of_grade _ e hg hr)

end General

end
end Brent.Paper2.Nonlinear.MarkedCyclicClosure
