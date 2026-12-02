import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits

/-! Actual cubic coefficient and graph conditions, using the same original
source localization. No generic inverse is specialized without a regular lift. -/
namespace Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
open RankSource RankPhysical ModularRegularAt
open Receiving (graphY gauge)
open Receiving.GraphReflection (BN hn dn lvN)
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

local macro "reg34" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact ModularRegularAt.zero _
    | exact ModularRegularAt.one _
    | apply ModularRegularAt.nat
    | apply ModularRegularAt.int
    | apply ModularRegularAt.add
    | apply ModularRegularAt.sub
    | apply ModularRegularAt.neg
    | apply ModularRegularAt.mul
    | apply ModularRegularAt.pow
    | apply ModularRegularAt.div
    | decide))

theorem graph_g1_regular (o : Fin 2) :
    At (ctx o) (ActualGraph.g1 base.A base.T base.z base.y)
      (ActualGraph.g1 anchor.A anchor.T anchor.z anchor.y) := by
  have hA := A_regular o
  have hT := T_regular o
  have hz := z_regular o
  have hy := y_regular o
  unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  reg34

theorem graphY_regular (o : Fin 2) :
    MatAt (ctx o) (graphY base.A base.T base.z base.y base.c)
      (graphY anchor.A anchor.T anchor.z anchor.y anchor.c) :=
  matrix_add (ctx o) (matrix_smul (ctx o) (z_regular o) (rawP_regular o))
    (matrix_smul (ctx o) (y_regular o) (rawQ_regular o))

theorem graphY_odd_regular (o : Fin 2) :
    MatAt (ctx o)
      (Receiving.GraphReflection.had base.physical
        (graphY base.A base.T base.z base.y base.c))
      (Receiving.GraphReflection.had anchor.physical
        (graphY anchor.A anchor.T anchor.z anchor.y anchor.c)) :=
  fun i j => ModularRegularAt.mul (ctx o) (graphY_regular o i j) (had_regular o i j)

theorem BN_regular (o : Fin 2) :
    MatAt (ctx o) (BN base.physical) (BN anchor.physical) := by
  have hA : At (ctx o) base.physical.A anchor.physical.A := A_regular o
  have hT : At (ctx o) base.physical.T anchor.physical.T := T_regular o
  have hz : At (ctx o) base.physical.z anchor.physical.z := z_regular o
  have hw := w_regular o
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [BN,PhysicalSource.L,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> reg34

theorem hn_regular (o : Fin 2) :
    At (ctx o) (hn base.physical) (hn anchor.physical) :=
  ModularRegularAt.add (ctx o) (BN_regular o 0 0) (BN_regular o 1 1)

theorem dn_regular (o : Fin 2) :
    At (ctx o) (dn base.physical) (dn anchor.physical) :=
  ModularRegularAt.sub (ctx o)
    (ModularRegularAt.mul (ctx o) (BN_regular o 0 0) (BN_regular o 1 1))
    (ModularRegularAt.mul (ctx o) (BN_regular o 0 1) (BN_regular o 1 0))

theorem reflection_regular (o : Fin 2) :
    At (ctx o) (Receiving.GraphReflection.F base.physical)
      (Receiving.GraphReflection.F anchor.physical) := by
  have hz : At (ctx o) base.physical.z anchor.physical.z := z_regular o
  have hd := dn_regular o
  have hh := hn_regular o
  unfold Receiving.GraphReflection.F
  reg34

theorem odd_scalar_regular (o : Fin 2) :
    At (ctx o) (lvN base.physical) (lvN anchor.physical) := by
  have hz : At (ctx o) base.physical.z anchor.physical.z := z_regular o
  have hd := dn_regular o
  have hh := hn_regular o
  have hf := reflection_regular o
  unfold lvN
  reg34

theorem graph_open (o : Fin 2) : Receiving.GraphReflection.GraphOpen base := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular o
  exact ⟨physical_open o,
    generic_ne (ModularRegularAt.add (ctx o) (A_regular o) (T_regular o)) (by decide),
    generic_ne (ModularRegularAt.sub (ctx o) (A_regular o) (T_regular o)) (by decide),
    generic_ne (ModularRegularAt.add (ctx o) (T_regular o)
      (ModularRegularAt.one (ctx o))) (by decide),
    generic_ne (graph_g1_regular o) (by decide),
    generic_ne (matrix_det (ctx o) (graphY_regular o)) (by decide),
    generic_ne (matrix_det (ctx o) (graphY_odd_regular o)) (by decide),
    generic_ne (reflection_regular o) (by decide),
    generic_ne (odd_scalar_regular o) (by decide),
    generic_ne (matrix_det (ctx o) (matrix_mul (ctx o) hV hJ)) (by decide),
    generic_ne (matrix_det (ctx o) (matrix_mul (ctx o) hVo hJ)) (by decide)⟩

theorem donor_delta_nonzero (o : Fin 2) : DonorAlgebra.delta base.physical ≠ 0 :=
  Receiving.ActualDonorUnits.delta_of_reference _ (physical_open o) (donor_reference o)

theorem Ec_nonzero (o : Fin 2) : Receiving.ActualDonorCancellation.Ec base ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hl⟩ := gauge_regular o
  have hA := A_regular o
  have h1 := ModularRegularAt.one (ctx o)
  have h := ModularRegularAt.div (ctx o)
    (ModularRegularAt.mul (ctx o) (ModularRegularAt.neg (ctx o) hA)
      (ModularRegularAt.add (ctx o) h1 hl)) hl (by decide)
  unfold Receiving.ActualDonorCancellation.Ec
  rw [Receiving.DonorDivisionBoundary.boundary_b base (graph_open o)]
  exact generic_ne h (by decide)

theorem shift_nonzero (o : Fin 2) (x : K)
    (hx : (PhysicalReference.refR base x).det ≠ 0) :
    (Receiving.shift (Receiving.X base) x).det ≠ 0 := by
  have h := congrArg Matrix.det
    (PhysicalReference.reference_linear base (physical_open o) (donor_reference o) x)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul] at h
  intro hz
  rw [hz,mul_zero] at h
  exact (mul_ne_zero hx (omega_nonzero o)) h

theorem left_shift_nonzero (o : Fin 2) :
    (Receiving.shift (Receiving.X base) firstRoot).det ≠ 0 :=
  shift_nonzero o firstRoot (left_reference_nonzero o)

theorem right_shift_nonzero (o : Fin 2) :
    (Receiving.shift (Receiving.X base) secondRoot).det ≠ 0 :=
  shift_nonzero o secondRoot (right_reference_nonzero o)

/-- All nineteen fields of the actual generic ordered chart, with no
source-dependent assumptions supplied by the caller. -/
theorem actual_openChart (a b : K) :
    Receiving.ActualCrossReduction.OpenChart base (orderedInput a b)
      firstRoot secondRoot := by
  let o : Fin 2 := 0
  obtain ⟨hs,hp⟩ := ordered_sum_prod o a b
  exact ⟨graph_open o,donor_delta_nonzero o,intertwiner_nonzero o,
    Q_nonzero o,ruling_matrix_nonzero o,ruling_zero_nonzero o,Ec_nonzero o,
    r_nonzero o,fixed_pencil_nonzero o,mobius_nonzero o,ordered_distinct o,
    hs,hp,left_shift_nonzero o,right_shift_nonzero o,
    left_reference_nonzero o,right_reference_nonzero o,
    left_gram_nonzero o,right_gram_nonzero o⟩

end
end Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
