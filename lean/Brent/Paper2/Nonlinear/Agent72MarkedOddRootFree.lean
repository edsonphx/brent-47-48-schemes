import Brent.Paper2.Nonlinear.Agent95MarkedDefect1

/-! Root-free reduction of the marked odd evaluation. A new cyclic
generator eliminates the constant companion-root coefficient once
the first cross axis and the linear coefficient are established.
The nonzero anchor is used only for cyclicity, not for vanishing. -/
namespace Brent.Paper2.Nonlinear.Agent72MarkedOdd
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
open Agent33MarkedDescentChart Agent33MarkedDescentFinal
open Residual Receiving
open Receiving.ActualCrossQuotient
open RelativeSourceSubstitution (ctx)
open RelativeSpectralCoordinates (krylov krylov_regular det_unit_of_regular)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

def rootFreeGenerator : FM := B*inv normMatrix
def rootFreeAnchor : RM :=
  ActualReceiverCyclic.anchorGenerator*inv normMatrix0

theorem rootFree_regular : RegularAt.MatAt ctx rootFreeGenerator rootFreeAnchor :=
  RegularAt.matrix_mul ctx ActualReceiverCyclic.gen_regular
    (RegularAt.matrix_inv ctx norm_regular norm_anchor_nonzero)

/-- The positive and negative norm-weighted generators have Krylov
matrices differing only by row signs. Reuse the exact rational
certificate instead of repeating an eight-by-eight determinant test. -/
theorem rootFree_anchor_nonzero : (krylov rootFreeAnchor).det≠0 := by
  have hg : Agent95MarkedDefect1.G0 = -rootFreeAnchor := rfl
  have hp (n : Nat) : (-rootFreeAnchor)^n =
      (-1 : Rat)^n • rootFreeAnchor^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (-rootFreeAnchor)^(n+1) = (-rootFreeAnchor)^n*(-rootFreeAnchor) :=
          pow_succ _ _
        _ = ((-1 : Rat)^n • rootFreeAnchor^n)*((-1 : Rat) • rootFreeAnchor) := by
          rw [ih,neg_one_smul]
        _ = (-1 : Rat)^(n+1) • rootFreeAnchor^(n+1) := by
          simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ]
  have he : krylov Agent95MarkedDefect1.G0 =
      Matrix.diagonal (fun i : Fin 8 => (-1 : Rat)^i.val)*krylov rootFreeAnchor := by
    rw [hg]
    ext i j
    simp only [krylov,hp,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul]
  have hn := Agent95MarkedDefect1.anchor_norm_cyclic
  rw [he,Matrix.det_mul] at hn
  intro hz
  exact hn (by rw [hz,mul_zero])

theorem rootFree_cyclic : IsUnit (krylov rootFreeGenerator) :=
  det_unit_of_regular ctx (krylov_regular ctx rootFree_regular)
    rootFree_anchor_nonzero

/-- The first cross axis alone supplies the original marked
even/odd commutation, without consuming any odd identity. -/
theorem cross_of_single_axis (ha : Agent66Completion.SingleAxis) :
    Commute Z B := by
  let W := Hl*Fref
  let H := Hm*Fref
  let J := Iref*Jl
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
  have hc := Agent46FinalTheorem.one_cross
    (Agent66Completion.one_axes_of_single ha)
  have hx : CommutatorIdentities.cross H J (N 0*Fref)=0 := by
    have he : Hm*Jl*N 0=N 0*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*(Iref*Jl)*(N 0*Fref)-
      (N 0*Fref)*(Iref*Jl)*(Hm*Fref)=0
    simp only [triple_binding,he,sub_self]
  have hb := Agent46FinalTheorem.single_cross W H J (N 0*Fref) ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hH hWJ hJW hx
  have hB : N 0*Fref=qoActual • (V 2*Fref) := by
    simpa [ActualNumerators.oddIndex] using odd_binding 0
  have he := hb.eq
  rw [show W=A+ell • (1 : M) from pencil_binding,hB,
    Matrix.mul_smul,Matrix.smul_mul] at he
  have he' := cancel_scalar _ qo_nonzero _ _ he
  rw [A_binding] at he'
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at he'
  have hz : Commute (V 0*Fref) (V 2*Fref) := add_right_cancel he'
  exact Agent33MarkedDescentFinal.descend_commute 0 2 hz

theorem norm_commutes (T : FM) (h : Commute Z T) :
    Commute normMatrix T := by
  have hh := (h.pow_left 2).eq
  rw [pow_two] at hh
  show normMatrix*T=T*normMatrix
  unfold normMatrix
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,hh,h.eq]

theorem adj_commutes (T : FM) (h : Commute Z T) :
    Commute adjNorm T := by
  have hi := Agent65CyclicClosure.inverse_commutes normMatrix T
    norm_nonzero (norm_commutes T h)
  show adjNorm*T=T*adjNorm
  rw [adjNorm,ActualReceiverRemainder.adj_eq_scaled _ norm_nonzero,
    Matrix.smul_mul,Matrix.mul_smul,hi.eq]

/-- One single root-free coefficient suffices: its vanishing
places the second odd matrix in the root-free cyclic centralizer.
Both physical commutators then vanish in the original formal field. -/
theorem constant_defect_of_linear (ha : Agent66Completion.SingleAxis)
    (h1 : defect1=0) : defect0=0 := by
  exact Agent95MarkedDefect1.defect0_of_cross_defect1
    (Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha)) h1

theorem marked_odd_of_single_coefficient
    (ha : Agent66Completion.SingleAxis) (h1 : defect1=0) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 :=
  marked_odd_of_coefficients (constant_defect_of_linear ha h1) h1

theorem dimension_rank_of_single_coefficient
    (ha : Agent66Completion.SingleAxis) (h1 : defect1=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  Agent95MarkedDefect1.dimension_rank_of_single_axis_defect1 ha h1

end
end Brent.Paper2.Nonlinear.Agent72MarkedOdd
