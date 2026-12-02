import Brent.Paper2.Residual.ActualReceiverFinalComposition
import Brent.Paper2.Nonlinear.BoundaryClosureIntegration
import Brent.Paper2.Nonlinear.WeightedCyclicCompletionAlternative

/-! Independent marked reduction. Instead of computing every entry
of the two original commutators, one may use commutation with the
square of the actual cyclic odd generator and four row coordinates
of each commutator. This is an exact characteristic-zero criterion,
not a claim that the square commutations have already been proved. -/
namespace Brent.Paper2.Nonlinear.MarkedCyclicClosure
open scoped BigOperators
open Residual Receiving
open RelativeSpectralCoordinates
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
  obtain ⟨U,hU⟩ := hu
  have h := congrArg (fun X : Mat => (↑U⁻¹ : Mat)*X) hk
  rw [← hU,← mul_assoc,Units.inv_mul,one_mul,mul_zero] at h
  exact h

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

section Marked
open ActualReceiverCyclic (gen cyclic gen_grade ref_grade)
open ActualReceiverRemainder (M value iRef iRef_nonzero)

def slice (i : Fin 4) : M := value i*inv iRef
def defect (i : Fin 4) : M := gen*slice i-slice i*gen

theorem slice_grade (i : Fin 4) : Graded (i.val/2) (slice i) := by
  unfold slice
  have h := graded_mul (RelativeActualPair.receiving_grade i)
    (RelativeActualPair.graded_inv_even iRef ref_grade iRef_nonzero)
  rwa [show (i.val/2+0)%2=i.val/2 by omega] at h

theorem defect0_grade : Graded 1 (defect 0) := by
  unfold defect
  exact graded_sub (graded_mul gen_grade (slice_grade 0))
    (graded_mul (slice_grade 0) gen_grade)

theorem defect3_grade : Graded 0 (defect 3) := by
  unfold defect
  exact graded_sub (graded_mul gen_grade (slice_grade 3))
    (graded_mul (slice_grade 3) gen_grade)

/-- The physical source criterion avoids all generic ordered-root
specializations. Its two square commutations and eight scalar row
entries are explicit obligations over the actual marked field. -/
theorem dimension_rank_of_marked_square_rows
    (h0 : Commute (gen^2) (slice 0))
    (h3 : Commute (gen^2) (slice 3))
    (r0 : rowData (defect 0) 1=0)
    (r3 : rowData (defect 3) 0=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 := by
  have h02 : Commute gen (slice 0) :=
    commute_of_square_graded_row gen (slice 0) 1 cyclic defect0_grade h0 r0
  have h23 : Commute gen (slice 3) :=
    commute_of_square_graded_row gen (slice 3) 0 cyclic defect3_grade h3 r3
  exact ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    h02.symm h23

/-- An exact three-premise interface using the denominator-cleared
physical scalar, with no independent finite-boundary assumption. -/
theorem dimension_rank_of_cross_cubic_raw
    (hx : MarkedDescentChart.CrossZeros)
    (h3 : OddClosure.CubicRulingClosure)
    (h0 : WeightedCyclicCompletion.coordinateRaw.c*WeightedCyclicCompletion.coordinateCubic.ccd=
      WeightedCyclicCompletion.coordinateRaw.ccd*WeightedCyclicCompletion.coordinateCubic.c) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  BoundaryClosureIdentities.dimension_rank_of_cross_cubic_coordinate hx h3
    (WeightedCyclicCompletion.coordinate_zero_iff_raw.mpr h0)

end Marked
end
end Brent.Paper2.Nonlinear.MarkedCyclicClosure
