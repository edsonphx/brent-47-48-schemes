import Brent.Paper2.Nonlinear.GraphTangentClosed
import Brent.Paper2.Residual.ActualReflectedTarget
import Brent.Paper2.Residual.RelativeReceivingRoot

/-! Use the closed tangent from the final-composition workstream in
the actual nonlinear receiving source. Invert the ruling matrix by
a scalar two-by-two determinant, without reducing the nested
certified matrix inverse or the archived odd correction. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingClosed
open PhysicalSource GraphReflection DonorDivisionBoundary GraphTangentClosed
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def alpha (b : GraphBase K) : K :=
  c0 (gauge b).h (gauge b).d b.z

def beta (b : GraphBase K) : K :=
  c1 (gauge b).h (gauge b).d b.z

def t0 (b : GraphBase K) : K :=
  -b.A⁻¹*beta b*(gauge b).B 0 1

def t1 (b : GraphBase K) : K :=
  b.A⁻¹*(alpha b+beta b*(gauge b).B 0 0)

theorem t0_binding (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).tg 1 1=t0 b := by
  rw [tangent_closed b u]
  simp [t0,alpha,beta,Jinv,Matrix.mul_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two,Matrix.one_apply]
  <;> ring

theorem t1_binding (b : GraphBase K) (u : GraphOpen b) :
    -(gauge b).tg 1 0=t1 b := by
  rw [tangent_closed b u]
  simp [t1,alpha,beta,Jinv,Matrix.mul_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two,Matrix.one_apply]
  <;> ring

def H (b : GraphBase K) : M2 :=
  !![t0 b,b.A*t1 b;t1 b,t0 b-cg b.physical*t1 b]

def delta (b : GraphBase K) : K :=
  t0 b*(t0 b-cg b.physical*t1 b)-b.A*(t1 b)^2

theorem det_H (b : GraphBase K) : (H b).det=delta b := by
  rw [Matrix.det_fin_two]
  simp [H,delta]
  <;> ring

def numerator (b : GraphBase K) : M2 :=
  !![t0 b-cg b.physical*t1 b,-b.A*t1 b;-t1 b,t0 b]

theorem inverse_H (b : GraphBase K) (hd : delta b≠0) :
    inv (H b)=(delta b)⁻¹ • numerator b := by
  apply inv_of_left
  have hm : numerator b*H b=delta b • (1 : M2 (K:=K)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [numerator,H,delta,Matrix.mul_apply,Matrix.smul_apply,
        smul_eq_mul,Matrix.one_apply,Fin.sum_univ_two] <;> ring
  rw [Matrix.smul_mul,hm,smul_smul,inv_mul_cancel₀ hd,one_smul]

def p0 (b : GraphBase K) : K :=
  ((t0 b-cg b.physical*t1 b)*quarticRemainder b 0-
    b.A*t1 b*quarticRemainder b 1)/delta b

def p1 (b : GraphBase K) : K :=
  (-t1 b*quarticRemainder b 0+t0 b*quarticRemainder b 1)/delta b

theorem ruling_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : delta b≠0) :
    ruling b (gauge b)=![p0 b,p1 b] := by
  unfold ruling
  dsimp only
  rw [t0_binding b u,t1_binding b u]
  change (inv (H b)).mulVec (quarticRemainder b)=_
  rw [inverse_H b hd]
  funext i
  fin_cases i <;>
    simp [p0,p1,numerator,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      smul_eq_mul,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

end Brent.Paper2.Nonlinear.Receiving.RulingClosed

namespace Brent.Paper2.Residual.ActualRulingClosed
open Nonlinear Receiving.RulingClosed
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked)
open RelativeReceivingRoot
noncomputable section

theorem H_binding :
    rulingMatrix movingBase (Receiving.gauge movingBase)=H movingBase := by
  unfold rulingMatrix
  dsimp only
  rw [t0_binding movingBase (ActualReflectedTarget.graphOpen _ moving_marked),
    t1_binding movingBase (ActualReflectedTarget.graphOpen _ moving_marked)]
  rfl

theorem delta_nonzero : delta movingBase≠0 := by
  rw [← det_H,← H_binding]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      rulingMatrix_regular rulingMatrix_anchor_nonzero)).ne_zero

/-- Exact full-series source binding; the determinant nonvanishing
is inherited from the rational marked regularity certificate. -/
theorem actual_ruling :
    Receiving.ruling movingBase (Receiving.gauge movingBase)=
      ![p0 movingBase,p1 movingBase] :=
  ruling_binding movingBase (ActualReflectedTarget.graphOpen _ moving_marked)
    delta_nonzero

end
end Brent.Paper2.Residual.ActualRulingClosed
