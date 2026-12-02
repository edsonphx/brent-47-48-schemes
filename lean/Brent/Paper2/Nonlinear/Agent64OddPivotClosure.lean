import Brent.Paper2.Nonlinear.Agent64OddPivotPolynomial
import Brent.Paper2.Nonlinear.Agent44OddClosureFinal
import Brent.Paper2.Nonlinear.Agent42OddDivisibilityOperator
import Brent.Paper2.Nonlinear.Agent52PhysicalUnits

/-! Bind the pure quadratic determinant cancellation to the actual
receiving chart and eliminate the common-pivot correction. No zero
of a modular coefficient is used as a characteristic-zero premise. -/
namespace Brent.Paper2.Nonlinear.Agent64OddPivot
open PhysicalSource SourceAlternating
open Receiving Receiving.ActualCubic Receiving.ActualCrossReduction
open Receiving.SourceAffineBinding Receiving.ActualAffineInverse
open Receiving.CubicBalance
open PhysicalReference (refR refU weightedZ rulingRatio)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem quad_col (b : Base K) (A B : M4 (K:=K)) :
    quad (col b*A*col b) (col b*B*col b) =
      (col b).det*((col b).det*quad A B) := by
  rw [quad_right_mul,quad_left_mul]

theorem quad_smul_left (a : K) (A B : M4 (K:=K)) :
    quad (a • A) B=a^2*quad A B := by
  simpa using quad_scale a (1 : K) A B

theorem quad_neg_right (A B : M4 (K:=K)) :
    quad A (-B)=quad A B := by
  simpa using quad_scale (1 : K) (-1 : K) A B

theorem raw_W_binding (b : Base K) (u : UnitOpen b) (x : K) :
    gram (receiver b 0+x • receiver b 1) (omega b) (receiver b 1)=
      gScale b • (col b*rawW b x*col b) := by
  rw [raw_pencil b u x,rec1 b u]
  unfold rawW gram
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,col_transpose,
    rec_transpose,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he : (col b*(pencil b x).transpose*rec b)*omega b*
      (rec b*p1 b*col b)=
      col b*((pencil b x).transpose*(rec b*omega b*rec b)*
        p1 b)*col b := by noncomm_ring
  rw [he,show rec b*omega b*rec b=rrFactor b • rr b from rr_binding b]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,gScale,
    div_eq_mul_inv,pow_two,mul_inv_rev]
  module

theorem physical_W_blocks (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) :
    block (Lfull b x*R b.physical 1) 0=
      gScale b.physical • (col b.physical*rawW b.physical x*col b.physical) ∧
    block (Lfull b x*R b.physical 1) 1=
      gScale (flip b.physical) •
        (col (flip b.physical)*rawW (flip b.physical) x*col (flip b.physical)) := by
  have he (g : Fin 2) :
      block (Lfull b x*R b.physical 1) g=
        gram (block (refR b x) g) (block (Om b.physical) g)
          (block (R b.physical 1) g) := by
    unfold Lfull gram
    rw [block_mul _ _ (even_mul (even_transpose (reference_even b x)) (omega_even _)),
      block_mul _ _ (even_transpose (reference_even b x)),block_transpose]
  constructor
  · rw [he,(omega_block b.physical).1,PhysicalReference.refR,cache_eq,
      block_add,block_smul,(block_receiver b.physical 0 (by decide)).1,
      (block_receiver b.physical 1 (by decide)).1]
    exact raw_W_binding b.physical u x
  · rw [he,(omega_block b.physical).2,PhysicalReference.refR,cache_eq,
      block_add,block_smul,(block_receiver b.physical 0 (by decide)).2,
      (block_receiver b.physical 1 (by decide)).2]
    exact raw_W_binding (flip b.physical) u.flip x

theorem weighted_quad_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x : K) :
    quad (block (Lfull b x*R b.physical 1) 0) (block (weightedZ b) 0)=
      quad (block (Lfull b x*R b.physical 1) 1) (block (weightedZ b) 1) := by
  obtain ⟨w0,w1⟩ := physical_W_blocks b u x
  obtain ⟨z0,z1⟩ := Z_blocks b u hd hc
  rw [w0,w1,z0,z1,z_factor b.physical hr,
    z_factor (flip b.physical) (neg_ne_zero.mpr hr)]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [quad_scale,quad_scale,quad_col,quad_col,gScale_flip,zWeight_flip,
    zScale_flip,col_flip,quad_flip]

theorem physical_quad_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x : K) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    quad (block (R b.physical 1) 0) (block (refU b x) 0)=
      quad (block (R b.physical 1) 1) (block (refU b x) 1) := by
  let L := Lfull b x
  have hU (g : Fin 2) : block L g*block (refU b x) g=block (weightedZ b) g := by
    have h := congrArg (fun M : M8 => block M g)
      (PhysicalReference.reference_pairing b x hL)
    change block (L*refU b x) g=block (weightedZ b) g at h
    rwa [block_mul _ _ (L_even b x)] at h
  have hW (g : Fin 2) : block L g*block (R b.physical 1) g=
      block (L*R b.physical 1) g := (block_mul _ _ (L_even b x) g).symm
  have h := weighted_quad_common b u hd hc hr x
  change quad (block (L*R b.physical 1) 0) (block (weightedZ b) 0)=
    quad (block (L*R b.physical 1) 1) (block (weightedZ b) 1) at h
  rw [← hW 0,← hW 1,← hU 0,← hU 1,quad_left_mul,quad_left_mul] at h
  have hb : (block L 0).det=(block L 1).det :=
    ActualPureCubic.L_balanced b u x hR
  rw [hb] at h
  have hi := congrArg Matrix.det (block_right_inv L (L_even b x) hL 1)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  have hn : (block L 1).det≠0 := by
    intro hz
    rw [hz,zero_mul] at hi
    exact zero_ne_one hi
  exact mul_left_cancel₀ hn h

/-- The actual receiving cubic has no pure quadratic terms. This
is the missing determinant identity needed for the raw-to-reduced
quadratic axis transport, independently of the odd rank elimination. -/
theorem chart_quadratics {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    (chartCoeff b l m).cc=0 ∧ (chartCoeff b l m).dd=0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hl := physical_quad_common b o.graph.physical hd hc o.r l o.refL o.gramL
  have hm := physical_quad_common b o.graph.physical hd hc o.r m o.refR o.gramR
  have hconst (g : Fin 2) : block (chartConstant b l m) g=
      (m-l) • block (R b.physical 1) g := by
    rw [chartConstant_eq,block_smul]
  constructor
  · change (coeff (block (chartConstant b l m) 0) (block (-refU b l) 0)
      (block (refU b m) 0)).cc-
      (coeff (block (chartConstant b l m) 1) (block (-refU b l) 1)
      (block (refU b m) 1)).cc=0
    rw [cc_eq_quad,cc_eq_quad,hconst 0,hconst 1,
      Worker08.block_neg,Worker08.block_neg,quad_neg_right,quad_neg_right,
      quad_smul_left,quad_smul_left,hl,sub_self]
  · change (coeff (block (chartConstant b l m) 0) (block (-refU b l) 0)
      (block (refU b m) 0)).dd-
      (coeff (block (chartConstant b l m) 1) (block (-refU b l) 1)
      (block (refU b m) 1)).dd=0
    rw [dd_eq_quad,dd_eq_quad,hconst 0,hconst 1,
      quad_smul_left,quad_smul_left,hm,sub_self]

section Marked
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent44OddClosure
open Agent30OddRankActual (physical physicalRef)
open Agent30OddRankPolynomial (rulingM)
open Receiving.ActualOddRulingDegree Receiving.ActualDonorCancellation
open Receiving.Agent42OddDivisibility
local instance : DecidableEq Agent30OddRankSource.K := Classical.decEq _

theorem actual_chart_quadratics :
    (chartCoeff base firstRoot secondRoot).cc=0 ∧
      (chartCoeff base firstRoot secondRoot).dd=0 :=
  chart_quadratics (Agent34PhysicalUnits.actual_openChart 0 0)

theorem actual_pivotCorrection_zero (g : Fin 2) : pivotCorrection g=0 := by
  simp [pivotCorrection,actual_chart_quadratics.1,actual_chart_quadratics.2]

/-- The K2 factorization is now sufficient on its own: the subtraction
correction is proved zero using the determinant, not assumed zero
using a raw commutator proportionality. -/
theorem quadraticClosure_of_factor
    (hf : ∃ C : M8 (K:=Agent30OddRankSource.K), ∀ x,
      K2 base (rulingRatio base) x=qscalar base x^2 • C) :
    QuadraticRulingClosure := by
  intro g
  rw [actual_pivotCorrection_zero]
  apply sub_eq_zero.mpr
  have o := Agent34PhysicalUnits.actual_openChart 0 0
  have hr := source_quadratic_ruling o Agent52PhysicalUnits.genericLrow_nonzero
    Agent52PhysicalUnits.generic_eta_den_nonzero hf
  have h := quadratic_ruling_block base o.graph.physical actualInput
    firstRoot secondRoot (Agent34PhysicalUnits.omega_nonzero 0) hr g
  simpa only [weightedDifference,rulingM,physical,physicalRef,if_true,if_false,
    blocks_agree,SmallDet.det4_eq,one_mul,← Lfull,Matrix.smul_mul] using h

/-- K3 transport does not use the quadratic coefficient cancellation. -/
theorem cubicClosure_of_factor
    (hf : ∃ C : M8 (K:=Agent30OddRankSource.K), ∀ x,
      K3 base (rulingRatio base) x=qscalar base x • C) :
    CubicRulingClosure := by
  intro g
  apply sub_eq_zero.mpr
  have o := Agent34PhysicalUnits.actual_openChart 0 0
  have hr := source_cubic_ruling o Agent52PhysicalUnits.genericLrow_nonzero
    Agent52PhysicalUnits.generic_eta_den_nonzero hf
  have h := cubic_ruling_block base o.graph.physical actualInput
    (rulingRatio base) firstRoot secondRoot (Agent34PhysicalUnits.omega_nonzero 0) hr g
  simpa only [weightedDifference,rulingM,physical,physicalRef,if_true,if_false,
    blocks_agree,SmallDet.det4_eq,← Lfull,rulingD,Matrix.smul_mul] using h

end Marked
end Brent.Paper2.Nonlinear.Agent64OddPivot
