import Brent.Paper2.Nonlinear.Agent64OddPivotPolynomial
import Brent.Paper2.Nonlinear.Agent44OddClosurePivot

/-! Agent 47: physical pure quadratic determinant coefficients.
The unsymmetrized cross Gram, rather than the ordinary skew Gram,
is the input of the raw flip identity. All normalization factors
are retained before cancellation of the common physical determinant. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent83QuadraticDet
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualPureCubic ActualCubic
open Brent.Paper2.Nonlinear.Agent64OddPivot
open PhysicalReference (refR refU weightedZ)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem raw_cross_gram (b : Base K) (u : UnitOpen b) (x : K) :
    gram (receiver b 0+x • receiver b 1) (omega b) (receiver b 1)=
      gScale b • (col b*rawW b x*col b) := by
  rw [raw_pencil b u x,rec1 b u]
  unfold gram
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,col_transpose,
    rec_transpose,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he : (col b*(pencil b x).transpose*rec b)*omega b*
      (rec b*p1 b*col b)=
      col b*((pencil b x).transpose*(rec b*omega b*rec b)*p1 b)*col b := by
    noncomm_ring
  rw [he,show rec b*omega b*rec b=rrFactor b • rr b from rr_binding b]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,rawW,gram,gScale,
    div_eq_mul_inv,pow_two,mul_inv_rev]
  module

theorem physical_cross_gram_blocks (b : GraphBase K)
    (u : UnitOpen b.physical) (x : K) :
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
    exact raw_cross_gram b.physical u x
  · rw [he,(omega_block b.physical).2,PhysicalReference.refR,cache_eq,
      block_add,block_smul,(block_receiver b.physical 0 (by decide)).2,
      (block_receiver b.physical 1 (by decide)).2]
    exact raw_cross_gram (flip b.physical) u.flip x

/-- Both column gauges are present: their total determinant weight
is det(col)^2, not a single determinant or a Pfaffian weight. -/
theorem normalized_raw_quad (b : Base K) (hr : b.r≠0) (x : K) :
    quad (gScale b • (col b*rawW b x*col b))
      (zWeight b • (col b*zNumer b*col b)) =
      gScale b^2*(zWeight b*zScale b)^2*(col b).det^2*
        quad (rawW b x) (tiny b) := by
  rw [z_factor b hr]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [quad_scale,quad_right_mul,quad_left_mul]
  ring

theorem physical_quad_common (b : GraphBase K)
    (u : UnitOpen b.physical) (hd : (D b.physical 1).det≠0)
    (hc : cgDen b.physical≠0) (hr : b.r≠0) (x : K) :
    quad (block (Lfull b x*R b.physical 1) 0) (block (weightedZ b) 0)=
      quad (block (Lfull b x*R b.physical 1) 1) (block (weightedZ b) 1) := by
  obtain ⟨w0,w1⟩ := physical_cross_gram_blocks b u x
  obtain ⟨z0,z1⟩ := Z_blocks b u hd hc
  rw [w0,w1,z0,z1,normalized_raw_quad _ hr,
    normalized_raw_quad _ (neg_ne_zero.mpr hr),gScale_flip,zWeight_flip,
    zScale_flip,col_flip,quad_flip]

/-- Transport the raw polynomial equality through the invertible
physical left multiplier, using the actual common determinant. -/
theorem pure_quadratic_polarization (b : GraphBase K)
    (u : UnitOpen b.physical) (hd : (D b.physical 1).det≠0)
    (hc : cgDen b.physical≠0) (hr : b.r≠0) (x : K)
    (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) :
    quad (block (R b.physical 1) 0) (block (refU b x) 0)=
      quad (block (R b.physical 1) 1) (block (refU b x) 1) := by
  let L := Lfull b x
  have hU (g : Fin 2) : block L g*block (refU b x) g=block (weightedZ b) g := by
    have h := congrArg (fun M : M8 (K:=K) => block M g)
      (PhysicalReference.reference_pairing b x hL)
    change block (L*refU b x) g=block (weightedZ b) g at h
    rwa [block_mul _ _ (L_even b x)] at h
  have hW (g : Fin 2) : block L g*block (R b.physical 1) g=
      block (L*R b.physical 1) g :=
    (block_mul _ _ (L_even b x) g).symm
  have hp (g : Fin 2) :
      (block L g).det*quad (block (R b.physical 1) g) (block (refU b x) g)=
        quad (block (L*R b.physical 1) g) (block (weightedZ b) g) := by
    rw [← quad_left_mul,hW,hU]
  have h0 := hp 0
  have h1 := hp 1
  have hb : (block L 0).det=(block L 1).det := L_balanced b u x hR
  rw [hb,physical_quad_common b u hd hc hr x] at h0
  have hi := congrArg Matrix.det (block_right_inv L (L_even b x) hL 1)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  apply mul_left_cancel₀ (show (block L 1).det≠0 by
    intro hz
    rw [hz,zero_mul] at hi
    exact zero_ne_one hi)
  exact h0.trans h1.symm

theorem quad_neg_right (A B : M4 (K:=K)) : quad A (-B)=quad A B := by
  have h := quad_scale (1 : K) (-1 : K) A B
  simpa using h

/-- Actual physical determinant coefficients, including the square
of root separation from the two constant rows. -/
theorem actual_pure_quadratic (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (l m : K)
    (hlR : (refR b l).det≠0) (hlL : (Lfull b l).det≠0)
    (hmR : (refR b m).det≠0) (hmL : (Lfull b m).det≠0) :
    (chartCoeff b l m).cc=0 ∧ (chartCoeff b l m).dd=0 := by
  have hs (A B : M4 (K:=K)) :
      quad ((m-l) • A) B=(m-l)^2*quad A B := by
    simpa using quad_scale (m-l) (1 : K) A B
  constructor
  · simp only [chartCoeff,difference,cc_eq_quad,chartConstant_eq,
      block_smul,Worker08.block_neg,quad_neg_right,hs]
    rw [pure_quadratic_polarization b u hd hc hr l hlR hlL,sub_self]
  · simp only [chartCoeff,difference,dd_eq_quad,chartConstant_eq,
      block_smul,hs]
    rw [pure_quadratic_polarization b u hd hc hr m hmR hmL,sub_self]

end Brent.Paper2.Nonlinear.Receiving.Agent83QuadraticDet
