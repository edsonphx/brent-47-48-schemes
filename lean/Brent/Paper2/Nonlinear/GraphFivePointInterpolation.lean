import Brent.Paper2.Nonlinear.CrossQuadraticEvaluation
import Brent.Paper2.Nonlinear.GraphPlaneCoordinates
import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.GraphGaugeCenter
import Brent.Paper2.Nonlinear.GraphSecantSampleRank
import Brent.Paper2.Nonlinear.AffineQuadraticEvaluationDeterminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact five-point recovery of the original graph cross coefficients.

The original six-sample determinant remains the rank certificate. Its
third sample is the original gauge center, so both original ordered-root
coordinates vanish there. Deleting that row and the constant monomial
gives the five evaluations at p2, p3, p5, p6 and p7, in their original
order. The determinant changes by the fourth power of the original
affine coordinate determinant.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open scoped BigOperators
open PhysicalSource GraphReflection GraphAxisCertificate ActualCrossReduction
open AffineQuadraticEvaluationDeterminant
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original lower-left plane direction is nonzero on the graph open. -/
theorem gauge_lower_left_ne (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).B 1 0≠0 := by
  have hm : b.T-b.A≠0 := sub_ne_zero.mpr (sub_ne_zero.mp u.minus).symm
  have hz : b.z+2≠0 := u.physical.z2
  have hwz : b.physical.w+b.z≠0 := u.physical.wz
  rw [gaugeB_binding b u]
  simp [BN,Matrix.smul_apply,smul_eq_mul,denB_ne _ u.physical u.plus,
    hm,u.Tp,hz,u.physical.w,hwz]

/-- The original graph open supplies the denominator of the checked
first-chord center identity. -/
theorem initial_sample_center (b : GraphBase K) (u : GraphOpen b)
    (hh : (gauge b).h≠0) :
    p4 b.z (gauge b).h (gauge b).d = ((gauge b).av,(gauge b).bv) := by
  have hd : centerDen b.z (gauge b).h (gauge b).d≠0 := by
    unfold centerDen
    rw [pow_two (gauge b).h,gauge_reflDen b u]
    exact div_ne_zero u.refl (pow_ne_zero 2 (denB_ne b.physical u.physical u.plus))
  exact initial_sample_center_of_denominator b u.physical.z1 hh hd

/-- The actual affine plane map sends its original gauge center to zero. -/
theorem center_coord_zero (b : GraphBase K) (l : K) :
    coord b l (gauge b).av (gauge b).bv=0 := by
  simp [coord,planeInput,planeAe,planeDelta]

/-- The central sample contributes zero to every original five-term
cross evaluation before graph compatibility is used. -/
theorem central_evaluation_zero (b : GraphBase K) (u : GraphOpen b)
    (hh : (gauge b).h≠0) (l m : K) (M : Fin 5 → M8 (K:=K)) :
    let p := samples b.z (gauge b).h (gauge b).d 2
    evalFive M (coord b l p.1 p.2) (coord b m p.1 p.2)=0 := by
  change evalFive M
    (coord b l (p4 b.z (gauge b).h (gauge b).d).1
      (p4 b.z (gauge b).h (gauge b).d).2)
    (coord b m (p4 b.z (gauge b).h (gauge b).d).1
      (p4 b.z (gauge b).h (gauge b).d).2)=0
  rw [initial_sample_center b u hh]
  simp [center_coord_zero,evalFive,CrossCoefficient.mon,Fin.sum_univ_succ]

theorem cx_frame (b : GraphBase K) (l : K) :
    cx b l = inv ((gauge b).V*(gauge b).J) 0 0+
      l*inv ((gauge b).V*(gauge b).J) 1 0 := by
  simp [cx,coord,planeInput,planeAe,planeDelta,Matrix.mul_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul]
  <;> ring

theorem ct_frame (b : GraphBase K) (l : K) :
    ct b l = (inv ((gauge b).V*(gauge b).J)*(gauge b).B) 0 0+
      l*(inv ((gauge b).V*(gauge b).J)*(gauge b).B) 1 0 := by
  simp [ct,coord,planeInput,planeAe,planeDelta,Matrix.mul_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul]
  <;> ring

/-- Exact determinant of the original ordered-root coordinate change. -/
theorem coordDet_frame (b : GraphBase K) (l m : K) :
    coordDet b l m=(m-l)*(inv ((gauge b).V*(gauge b).J)).det*(gauge b).B 1 0 := by
  rw [coordDet,cx_frame,ct_frame,cx_frame,ct_frame]
  exact root_coordinate_determinant _ _ l m

theorem coordDet_frame_denominator (b : GraphBase K) (u : GraphOpen b) (l m : K) :
    coordDet b l m=(m-l)*(gauge b).B 1 0/((gauge b).V*(gauge b).J).det := by
  have hi := congrArg Matrix.det (inv_left ((gauge b).V*(gauge b).J) u.evenFrame)
  rw [Matrix.det_mul,Matrix.det_one] at hi
  have hd : (inv ((gauge b).V*(gauge b).J)).det=
      1/((gauge b).V*(gauge b).J).det := (eq_div_iff u.evenFrame).mpr hi
  rw [coordDet_frame,hd]
  ring

/-- The original graph-open and ordered-root hypotheses already make
the affine coordinate determinant nonzero. -/
theorem coordDet_ne (b : GraphBase K) (u : GraphOpen b) (l m : K)
    (hlm : l≠m) : coordDet b l m≠0 := by
  rw [coordDet_frame_denominator b u l m]
  exact div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hlm.symm) (gauge_lower_left_ne b u)) u.evenFrame

/-- Original physical evaluations at p2, p3, p5, p6 and p7, in that order. -/
def fiveSampleMatrix (b : GraphBase K) (l m : K) : Matrix (Fin 5) (Fin 5) K :=
  fun i j =>
    let p := samples b.z (gauge b).h (gauge b).d ((2 : Fin 6).succAbove i)
    CrossCoefficient.mon (coord b l p.1 p.2) (coord b m p.1 p.2) j

/-- Delete only the original center row; retain the original six-point
determinant with its exact fourth-power coordinate factor. -/
theorem fiveSampleMatrix_det (b : GraphBase K) (u : GraphOpen b)
    (hh : (gauge b).h≠0) (l m : K) :
    (fiveSampleMatrix b l m).det=
      (coordDet b l m)^4*(sampleMatrix b.z (gauge b).h (gauge b).d).det := by
  let a : Fin 6 → K := fun i => (samples b.z (gauge b).h (gauge b).d i).1
  let t : Fin 6 → K := fun i => (samples b.z (gauge b).h (gauge b).d i).2
  let c : Fin 6 → K := fun i => coord b l (a i) (t i)
  let d : Fin 6 → K := fun i => coord b m (a i) (t i)
  have hc : c 2=0 := by
    change coord b l (p4 b.z (gauge b).h (gauge b).d).1
      (p4 b.z (gauge b).h (gauge b).d).2=0
    rw [initial_sample_center b u hh]
    exact center_coord_zero b l
  have hd : d 2=0 := by
    change coord b m (p4 b.z (gauge b).h (gauge b).d).1
      (p4 b.z (gauge b).h (gauge b).d).2=0
    rw [initial_sample_center b u hh]
    exact center_coord_zero b m
  have hf : fiveSampleMatrix b l m=fivePointEvaluation c d := by
    ext i j
    fin_cases j <;>
      simp [fiveSampleMatrix,fivePointEvaluation,positiveQuadraticRow,
        CrossCoefficient.mon,c,d,a,t,pow_two]
  have hs : sixPointEvaluation a t=sampleMatrix b.z (gauge b).h (gauge b).d := by
    ext i j
    fin_cases j <;> simp [sixPointEvaluation,quadraticRow,sampleMatrix,a,t,pow_two]
  have hlc : c=(fun i => coord b l 0 0+a i*cx b l+t i*ct b l) := by
    funext i
    exact coord_line b l (a i) (t i)
  have hld : d=(fun i => coord b m 0 0+a i*cx b m+t i*ct b m) := by
    funext i
    exact coord_line b m (a i) (t i)
  rw [hf,center_cofactor _ _ hc hd,hlc,hld,sixPointEvaluation_affine_det,hs]
  <;> rfl

/-- The existing rank certificate supplies the trace unit internally;
no new sample regularity or nonvanishing premise is introduced. -/
theorem fiveSampleMatrix_det_ne (b : GraphBase K) (u : GraphOpen b)
    (l m : K) (hlm : l≠m)
    (hr : (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0) :
    (fiveSampleMatrix b l m).det≠0 := by
  have hh := trace_ne_zero_of_sample_det_ne_zero b.z (gauge b).h (gauge b).d hr
  rw [fiveSampleMatrix_det b u hh]
  exact mul_ne_zero (pow_ne_zero 4 (coordDet_ne b u l m hlm)) hr

/-- Five noncentral physical graph evaluations annihilate all five
original coefficient matrices. The sample rank and root ordering are
exactly those of the original six-point interpolation interface. -/
theorem coefficients_of_five_points (b : GraphBase K) (u : GraphOpen b)
    (l m : K) (hlm : l≠m) (M : Fin 5 → M8 (K:=K))
    (hr : (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0)
    (he : ∀ n : Fin 6, n≠2 →
      let p := samples b.z (gauge b).h (gauge b).d n
      evalFive M (coord b l p.1 p.2) (coord b m p.1 p.2)=0) :
    ∀ k : Fin 5, M k=0 := by
  have hdet := fiveSampleMatrix_det_ne b u l m hlm hr
  have hu : IsUnit (fiveSampleMatrix b l m) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hz (i j : Fin 8) : (fun k : Fin 5 => M k i j)=0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [Matrix.mulVec_zero]
    funext n
    have h := congrArg (fun N : M8 (K:=K) => N i j)
      (he ((2 : Fin 6).succAbove n) (Fin.succAbove_ne _ _))
    simpa only [fiveSampleMatrix,Matrix.mulVec,dotProduct,evalFive,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using h
  intro k
  ext i j
  exact congrFun (hz i j) k

end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
