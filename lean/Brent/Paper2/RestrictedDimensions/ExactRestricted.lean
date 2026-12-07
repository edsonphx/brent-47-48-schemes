import Brent.Paper2.RestrictedDimensions.RankUpper
import Brent.Paper2.RestrictedDimensions.FamilyIndependence

/-! Publication-facing item-7 restricted statements: both special parameters,
all four supports, any characteristic-zero field. These theorems concern the
original fixed-external-factor coordinate quotient and its marked localization. -/
namespace Brent.Paper2.RestrictedDimensions

theorem special_restricted_dimension_exact {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) :
    ringKrullDim (RestrictedLocalRing (restrictedPoint (K:=K) i c)) = 25 :=
  le_antisymm (special_restricted_dimension_upper i c)
    (special_restricted_dimension_lower K i c)

/-- Exact characteristic-zero rank follows from the checked lower minor
and the genuine 25-dimensional algebraic family, not from modular rank
alone. -/
theorem special_restricted_rank_exact {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) :
    (restrictedJacobian (restrictedPoint (K:=K) i c)).rank = 551 := by
  let p := restrictedPoint (K:=K) i c
  have hlo := special_restricted_dimension_lower K i c
  have hup := restrictedLocalDimension_le p
  have he : Module.finrank K (Submodule.span K (Set.range
      (fun x : RestrictedVariable => fun e : EquationIndex (Fin 4) =>
        p.jacobianColumn x e.1 e.2.1 e.2.2))) = (restrictedJacobian p).rank :=
    (Matrix.rank_eq_finrank_span_cols (restrictedJacobian p)).symm
  rw [restricted_variable_count,he] at hup
  have h : 25 ≤ 576 - (restrictedJacobian p).rank := by
    exact_mod_cast hlo.trans hup
  have hr := special_rank_ge (K:=K) i c
  change 551 ≤ (restrictedJacobian p).rank at hr
  change (restrictedJacobian p).rank = 551
  omega

theorem special_restricted_regular {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) :
    IsRegularLocalRing (RestrictedLocalRing (restrictedPoint (K:=K) i c)) := by
  let p := restrictedPoint (K:=K) i c
  apply restrictedLocalRing_regular p
  have he : Module.finrank K (Submodule.span K (Set.range
      (fun x : RestrictedVariable => fun e : EquationIndex (Fin 4) =>
        p.jacobianColumn x e.1 e.2.1 e.2.2))) = (restrictedJacobian p).rank :=
    (Matrix.rank_eq_finrank_span_cols (restrictedJacobian p)).symm
  rw [restricted_variable_count,he]
  change ((576-(restrictedJacobian (restrictedPoint (K:=K) i c)).rank : Nat) :
    WithBot ℕ∞) ≤ ringKrullDim (RestrictedLocalRing (restrictedPoint (K:=K) i c))
  rw [special_restricted_rank_exact,special_restricted_dimension_exact]
  decide

end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.special_restricted_dimension_exact
#print axioms Brent.Paper2.RestrictedDimensions.special_restricted_rank_exact
#print axioms Brent.Paper2.RestrictedDimensions.special_restricted_regular
