import Brent.Paper2.Nonlinear.Agent76FinalClosureLeftFour
import Brent.Paper2.Nonlinear.Agent73CubicRulingClosureRemainder

/-! Agent 53. The c*d^2 slot is not a pure cubic coefficient.
The donor-only infinity cancellation relates it exactly to the pure
c^3 axis. A single lower-block column replacement then removes the
remaining reference inverse; the resulting scalar uses the fixed-source
ruling numerator, not the eta mixing coefficients.
No vanishing of the column-replacement determinant is assumed or asserted.
-/
namespace Brent.Paper2.Nonlinear.Agent89LeftScalar6Off
open PhysicalSource Receiving
open Receiving.ActualNumerators Receiving.ActualCrossReduction
open Receiving.ActualDonorCancellation Receiving.ActualOddRulingDegree
open Receiving.ActualAffineInverse Receiving.CubicBalance
open Receiving.Agent29FinalRemainder (reduced)
open PhysicalReference (rulingRatio)
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (aLeft aRight)
noncomputable section
local instance : DecidableEq K := Classical.decEq _
set_option maxHeartbeats 0

def v : Input K := Agent34PhysicalUnits.orderedInput 0 0

def raw (i j : Fin 8) : CubicReduction.Coeff K :=
  Receiving.Agent29FinalRemainder.unreduced base v firstRoot secondRoot 0 i j

def q : CubicReduction.Coeff K :=
  Receiving.ActualCubic.chartCoeff base firstRoot secondRoot

theorem mixed_expansion (i j : Fin 8) :
    Agent76FinalClosure.leftCoeff 6 i j =
      (raw i j).cdd-(raw i j).ccd/q.ccd*q.cdd := rfl

/-- Actual infinity cancellation, with the nonzero common factor
removed. Applies also to the diagonal coordinate (7,7). -/
theorem infinity_relation (i j : Fin 8) :
    aRight^2*Agent76FinalClosure.leftCoeff 5 i j+
      aLeft^2*Agent76FinalClosure.leftCoeff 6 i j=0 := by
  let n := reduced base v firstRoot secondRoot 0 i j
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have hp : n.ccd=0 := CubicReduction.leading_zero _ _
    Agent34PhysicalUnits.actual_ccd_nonzero
  have ho : n.ddd=0 := Receiving.Agent29FinalRemainder.left_pure o i j
  have h : Receiving.ActualOddInfinity.top n aRight (-aLeft)=0 :=
    (Receiving.Agent29FinalOddRows.actual_infinity_both o i j).1
  rw [Receiving.ActualOddInfinity.left_top_row n _ _ hp ho] at h
  have hb : aRight≠0 := (mix_nonzero o).2
  change aRight^2*n.ccc+aLeft^2*n.cdd=0
  apply mul_left_cancel₀ hb
  rw [mul_zero]
  linear_combination h

theorem pure_binding :
    Agent76FinalClosure.leftCoeff 5=cubicAxis base v firstRoot secondRoot :=
  Receiving.Agent42OddDivisibility.coefficient_cubic_left
    (Agent34PhysicalUnits.actual_openChart 0 0)

theorem slot6_zero_iff_pure (i j : Fin 8) :
    Agent76FinalClosure.leftCoeff 6 i j=0 ↔
      cubicAxis base v firstRoot secondRoot i j=0 := by
  have h := infinity_relation i j
  have h5 := congrFun (congrFun pure_binding i) j
  rw [h5] at h
  have ha : aLeft≠0 := (mix_nonzero (Agent34PhysicalUnits.actual_openChart 0 0)).1
  have hb : aRight≠0 := (mix_nonzero (Agent34PhysicalUnits.actual_openChart 0 0)).2
  constructor
  · intro hz
    rw [hz,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hb)
  · intro hz
    rw [hz,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha)

section Column
variable {F : Type*} [Field F]

/-- Replace column 3 of the reference block by column 2 of the
numerator. The coefficient sought is row 3, column 2. -/
def splice (A B : M4 (K:=F)) : M4 :=
  fun i j => if j=3 then B i 2 else A i j

theorem splice_mul (A C : M4 (K:=F)) :
    splice A (A*C)=A*splice 1 C := by
  ext i j
  by_cases h : j=3
  · subst j
    simp [splice,Matrix.mul_apply]
  · simp [splice,h,Matrix.mul_apply,Matrix.one_apply]

theorem splice_one_det (C : M4 (K:=F)) :
    (splice 1 C).det=C 3 2 := by
  rw [← SmallDet.det4_eq]
  norm_num [splice,SmallDet.det4,SmallDet.det3,Matrix.one_apply,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]

theorem splice_det_mul (A C : M4 (K:=F)) :
    (splice A (A*C)).det=A.det*C 3 2 := by
  rw [splice_mul,Matrix.det_mul,splice_one_det]
end Column

def certificate : K :=
  (splice (block (Lfull base firstRoot) 1)
    (block (K3 base (rulingRatio base) firstRoot) 1)).det

def scale : K :=
  e base (rulingRatio base) firstRoot^2 * pg base firstRoot

theorem scale_ne : scale≠0 := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have h := (actual_ruling_roots base v firstRoot secondRoot o.p0 o.sum o.prod).1
  have hd := rulingD_ne base (rulingRatio base) firstRoot secondRoot h o.mobius
  unfold scale pg
  rw [e_root base (rulingRatio base) firstRoot secondRoot h]
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hd (sub_ne_zero.mpr o.distinct.symm)))
    (pfG_ne base firstRoot o.refL o.gramL 0)

theorem reference_block_ne : (block (Lfull base firstRoot) 1).det≠0 := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have h := congrArg Matrix.det
    (block_right_inv (Lfull base firstRoot) (L_even base firstRoot) o.gramL 1)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact zero_ne_one h

/-- Exact Cramer extraction in the original physical gauge. All
scalar factors on the right are certified units, independently of
the vanishing sought. -/
theorem certificate_binding :
    certificate=(block (Lfull base firstRoot) 1).det *
      (scale*cubicAxis base v firstRoot secondRoot 7 6) := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have hd := donorRefUnit base o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne base o.graph
  have h := K3_binding base o.graph.physical v (rulingRatio base)
    firstRoot secondRoot hd hc o.r o.refL o.gramL
    (Receiving.Agent42OddDivisibility.source_f_binding o
      Agent52PhysicalUnits.genericLrow_nonzero Agent52PhysicalUnits.generic_eta_den_nonzero)
  unfold certificate
  rw [h,block_smul,block_mul _ _ (L_even base firstRoot),← Matrix.mul_smul,
    splice_det_mul,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem target_iff_certificate :
    Agent76FinalClosure.leftCoeff 6 7 6=0 ↔ certificate=0 := by
  rw [slot6_zero_iff_pure,certificate_binding]
  constructor
  · intro h
    rw [h,mul_zero,mul_zero]
  · intro h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left reference_block_ne)).resolve_left scale_ne

end
end Brent.Paper2.Nonlinear.Agent89LeftScalar6Off
