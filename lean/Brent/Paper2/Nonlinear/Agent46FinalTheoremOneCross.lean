import Brent.Paper2.Nonlinear.Agent46FinalTheoremTwoPencils

/-! Bind the two-pencil reduction to the actual generic 128-column
cross operator and the original marked Brent local ring. Only the
h=0 pure-axis pair is needed directly for the final dimension. -/
namespace Brent.Paper2.Nonlinear.Agent46FinalTheorem
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
open Agent33MarkedDescentChart Agent33MarkedDescentFinal
open Residual Receiving PhysicalReference
open Receiving.ActualCrossQuotient Receiving.ActualCrossReduction
open Receiving.ActualGenericCrossRows
open Receiving.Agent26CrossBoundary (column)
open CrossProjectorBinding (vec offBlock)
open Agent27RankSource (base firstRoot secondRoot)
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _

def OneAxes : Prop :=
  leftMatrix base ActualGenericCrossClosure.v firstRoot secondRoot 0 0=0 ∧
  rightMatrix base ActualGenericCrossClosure.v firstRoot secondRoot 0 1=0

/-- In both parity blocks, only the axes of the first odd slice
enter its independent 128-column generic rank elimination. -/
theorem one_axis_entry (ha : OneAxes) (g : Fin 2) (i : Fin 32) :
    actualVector base ActualGenericCrossClosure.v firstRoot secondRoot 0 g
      (GenericCrossRank128.axisColumn i)=0 := by
  by_cases hi : i.val<16
  · let e : Fin 16 := ⟨i.val,hi⟩
    have eq : GenericCrossRank128.axisColumn i=column 0 0 e := by
      apply Fin.ext
      simp [GenericCrossRank128.axisColumn,column,e,hi]
    rw [eq,actualVector,pack_at]
    simp [coefficients,ha.1,vec,offBlock,CrossProjectorBinding.blockAt8]
  · let e : Fin 16 := ⟨i.val-16,by have ht := i.isLt; omega⟩
    have eq : GenericCrossRank128.axisColumn i=column 1 1 e := by
      apply Fin.ext
      have ht := i.isLt
      simp [GenericCrossRank128.axisColumn,column,e,hi] <;> omega
    rw [eq,actualVector,pack_at]
    simp [coefficients,ha.2,vec,offBlock,CrossProjectorBinding.blockAt8]

theorem one_vector_zero (ha : OneAxes) (g : Fin 2) :
    actualVector base ActualGenericCrossClosure.v firstRoot secondRoot 0 g=0 := by
  apply GenericCrossRank128.actual_kernel g
  · intro i
    rw [ActualGenericCrossClosure.source_same,ActualGenericCrossClosure.left_root_same,
      ActualGenericCrossClosure.right_root_same]
    exact interior_divisibility (Agent34PhysicalUnits.actual_openChart 0 0)
      Agent34PhysicalUnits.actual_ccd_nonzero (Agent34PhysicalUnits.receiver_reference 0)
      (Agent34PhysicalUnits.omega_nonzero 0) 0 g i
  · exact one_axis_entry ha g

theorem one_left_zero (ha : OneAxes) (k : Fin 5) :
    leftMatrix base gv firstRoot secondRoot 0 k=0 := by
  have h := zero_of_packed (Agent34PhysicalUnits.actual_openChart 0 0) 0
    (one_vector_zero ha) 0 k
  simpa [coefficients,ActualGenericCrossClosure.v,gv] using h

theorem one_cross (ha : OneAxes) :
    CommutatorIdentities.cross Hm Jl (N 0)=0 := by
  have he := left_lift genericMap generic_open Agent34PhysicalUnits.actual_ccd_nonzero
    (Agent34PhysicalUnits.receiver_reference 0) (Agent34PhysicalUnits.omega_nonzero 0)
    0 chartLeft chartRight chart_cubic
  change CommutatorIdentities.cross Hm Jl (N 0)=_ at he
  rw [he]
  simp [liftFive,one_left_zero ha]

/-- Both actual odd evaluations and just the first cross evaluation
supply the original two commutators used by marked cyclicity. -/
theorem original_commutes_one_cross
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : OddZeros) :
    Commute (V 0*Fref) (V 2*Fref) ∧
    Commute (V 2*Fref) (V 3*Fref) := by
  let W := Hl*Fref
  let H := Hm*Fref
  let J := Iref*Jl
  let J' := Iref*Jm
  let B := N 0*Fref
  let C := N 1*Fref
  have hFI : Fref*Iref=1 := inv_left _ Iref_nonzero
  have hIF : Iref*Fref=1 := inv_right _ Iref_nonzero
  have hH : H=W+(emm-ell) • (1 : M) := by
    dsimp [H,W]
    rw [← even_binding.1,← even_binding.2,Matrix.add_mul,Matrix.add_mul,
      Matrix.smul_mul,Matrix.smul_mul,hIF]
    module
  have hWJ : W*J=ql • (1 : M) := by
    dsimp [W,J]
    calc
      _ = Hl*(Fref*Iref)*Jl := by noncomm_ring
      _ = _ := by rw [hFI,mul_one,inverse_left.1]
  have hJW : J*W=ql • (1 : M) := by
    dsimp [J,W]
    calc
      _ = Iref*(Jl*Hl)*Fref := by noncomm_ring
      _ = _ := by rw [inverse_left.2,Matrix.mul_smul,mul_one,Matrix.smul_mul,hIF]
  have hHJ : H*J'=qm • (1 : M) := by
    dsimp [H,J']
    calc
      _ = Hm*(Fref*Iref)*Jm := by noncomm_ring
      _ = _ := by rw [hFI,mul_one,inverse_right.1]
  have hJH : J'*H=qm • (1 : M) := by
    dsimp [J',H]
    calc
      _ = Iref*(Jm*Hm)*Fref := by noncomm_ring
      _ = _ := by rw [inverse_right.2,Matrix.mul_smul,mul_one,Matrix.smul_mul,hIF]
  have hTriple (T X Y : M) :
      (X*Fref)*(Iref*T)*(Y*Fref)=(X*T*Y)*Fref := by
    calc
      _ = (X*(Fref*Iref)*T*Y)*Fref := by noncomm_ring
      _ = _ := by rw [hFI,mul_one]
  have hx : CommutatorIdentities.cross H J B=0 := by
    have he : Hm*Jl*N 0=N 0*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*(Iref*Jl)*(N 0*Fref)-
      (N 0*Fref)*(Iref*Jl)*(Hm*Fref)=0
    simp only [hTriple,he,sub_self]
  have hy (T : M) (he : N 0*T*N 1=N 1*T*N 0) :
      B*(Iref*T)*C=C*(Iref*T)*B := by
    dsimp [B,C]
    simp only [hTriple,he]
  have ht : emm-ell≠0 := sub_ne_zero.mpr roots_distinct.symm
  have hb := single_cross W H J B ql (emm-ell) ql_nonzero ht hH hWJ hJW hx
  have hbc := odd_of_two_pencils W H J J' B C ql qm (emm-ell)
    ql_nonzero qm_nonzero ht hH hWJ hJW hHJ hJH hb
    (hy Jl (sub_eq_zero.mp (odd_left ho)))
    (hy Jm (sub_eq_zero.mp (odd_right ho)))
  have hW : W=V 0*Fref+ell • (1 : M) := by
    dsimp [W]
    rw [← even_binding.1,Matrix.add_mul,Matrix.smul_mul,hIF]
  have hB : B=qoActual • (V 2*Fref) := by
    simpa [B,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 0)
  have hC : C=qoActual • (V 3*Fref) := by
    simpa [C,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 1)
  constructor
  · have he := hb.eq
    rw [hW,hB] at he
    simp only [Matrix.mul_smul,Matrix.smul_mul] at he
    have he := cancel_scalar _ qo_nonzero _ _ he
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one] at he
    exact add_right_cancel he
  · have he := hbc.eq
    rw [hB,hC] at he
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at he
    exact cancel_scalar _ (mul_ne_zero qo_nonzero qo_nonzero) _ _ he

theorem marked_receiving_of_one_axes (ha : OneAxes) (ho : OddZeros) :
    ActualPhysicalClosure.ReceivingCompatible := by
  obtain ⟨h02,h23⟩ := original_commutes_one_cross (one_cross ha) ho
  exact ActualReceiverFinalComposition.receiving_of_two_commutes
    (descend_commute 0 2 h02) (descend_commute 2 3 h23)

/-- Exact original marked result under the reduced set of physical
inputs. This is NOT yet an unconditional dimension theorem. -/
theorem dimension_rank_of_one_axes_odd (ha : OneAxes) (ho : OddZeros) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (marked_receiving_of_one_axes ha ho)

/-- Equivalently, the single needed cross family can be established
by its left-axis identity in the two ordered-root charts. -/
theorem one_axes_of_ordered_left
    (hl : leftMatrix base gv firstRoot secondRoot 0 0=0)
    (hr : leftMatrix base gv secondRoot firstRoot 0 0=0) : OneAxes := by
  constructor
  · exact hl
  · change rightMatrix base gv firstRoot secondRoot 0 1=0
    rw [CrossCommonPivotSwap.right_axis_is_swapped_left generic_open
      Agent34PhysicalUnits.actual_ccd_nonzero 0]
    exact hr

end
end Brent.Paper2.Nonlinear.Agent46FinalTheorem
