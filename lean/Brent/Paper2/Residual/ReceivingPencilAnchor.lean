import Brent.Paper2.Residual.ReceivingPencilPolynomial
import Brent.Paper2.Nonlinear.ReceivingAnchorSimpleRoot

/-! The original physical receiving pencil at its selected u=1 rational
anchor, with an exact simple-root certificate. -/
namespace Brent.Paper2.Residual.RelativeReceivingRoot
open scoped BigOperators
open Nonlinear
open PhysicalSource (M8)
noncomputable section

/-- The cubic numerator is an affine matrix pencil in the last
receiving coordinate. The correction eta does not enter it. -/
def offset {F : Type*} [Field F] [DecidableEq F]
    (s : Receiving.Source F) (u a : F) : M8 (K:=F) :=
  Receiving.S s ⟨u,a,0⟩*PhysicalSource.R s.base.physical 1-
    Receiving.Q s.base*(a • PhysicalSource.D s.base.physical 1)

def slope {F : Type*} [Field F] [DecidableEq F]
    (s : Receiving.Source F) : M8 (K:=F) :=
  Receiving.Q s.base*PhysicalSource.D s.base.physical 0

theorem pencil_identity {F : Type*} [Field F] [DecidableEq F]
    (s : Receiving.Source F) (v : Receiving.Input F) :
    Receiving.cubicMatrix s v=offset s v.u v.a+v.b • slope s := by
  unfold Receiving.cubicMatrix offset slope
  rw [Receiving.cache_eq]
  have hS : Receiving.S s v=Receiving.S s ⟨v.u,v.a,0⟩ := rfl
  rw [hS,Matrix.mul_sub,Matrix.mul_smul]
  abel

def offsetMark : M8 (K:=Rat) :=
  offset Receiving.anchorSource Receiving.anchorInput.u Receiving.anchorInput.a
def slopeMark : M8 (K:=Rat) := slope Receiving.anchorSource

theorem anchor_eval :
    (cubicPolynomial offsetMark slopeMark).eval Receiving.anchorInput.b=0 := by
  rw [cubicPolynomial_eval]
  have he := pencil_identity Receiving.anchorSource Receiving.anchorInput
  change Receiving.cubicMatrix Receiving.anchorSource Receiving.anchorInput=
    offsetMark+Receiving.anchorInput.b • slopeMark at he
  rw [← he]
  exact Receiving.anchor_cubic

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Exact rational simple-root check at the u=1 anchor. It is not
the separate u=0 reduced cubic certificate. -/
theorem anchor_derivative_nonzero :
    (cubicPolynomial offsetMark slopeMark).derivative.eval Receiving.anchorInput.b≠0 := by
  have hc : offsetMark + Receiving.anchorInput.b • slopeMark =
      Receiving.anchorCubicMatrix :=
    (pencil_identity Receiving.anchorSource Receiving.anchorInput).symm.trans
      Receiving.anchor_cubic_matrix
  have hs : slopeMark = Receiving.anchorCubicSlope := Receiving.anchor_cubic_slope
  have he : (cubicPolynomial offsetMark slopeMark).comp
      (Polynomial.X + Polynomial.C Receiving.anchorInput.b) =
      Receiving.anchorCenteredCubic := by
    rw [cubicPolynomial_comp_shift, hc, hs]
    rfl
  have h := Receiving.anchor_centered_simple
  rw [← he] at h
  simpa [Polynomial.derivative_comp] using h


end
end Brent.Paper2.Residual.RelativeReceivingRoot
