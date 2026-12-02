import Brent.Paper2.Residual.Pullback
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Linear maps for the residual coefficients. The perturbed ratios,
the inverse references and X,Z are frozen coefficients in the local
ring. Only the common omitted residual vector is the linear argument. -/
namespace Brent.Paper2.Residual.LinearOperators
open Spectral NormalizedTotal

variable {R I V : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module R V]

def left (A : Mat I R) (F : V →ₗ[R] Mat I R) : V →ₗ[R] Mat I R where
  toFun v := A*F v
  map_add' x y := by simp [Matrix.mul_add]
  map_smul' c x := by simp [Matrix.mul_smul]

def right (F : V →ₗ[R] Mat I R) (A : Mat I R) : V →ₗ[R] Mat I R where
  toFun v := F v*A
  map_add' x y := by simp [Matrix.add_mul]
  map_smul' c x := by simp [Matrix.smul_mul]

/-- E_i - a_i E_0, followed by the inverse actual reference. -/
def normalization (a : Mat I R) (U : (Mat I R)ˣ)
    (F F₀ : V →ₗ[R] Mat I R) : V →ₗ[R] Mat I R :=
  right (F-left a F₀) (↑U⁻¹ : Mat I R)

def comm (a btilde : Mat I R)
    (A B : V →ₗ[R] Mat I R) : V →ₗ[R] Mat I R :=
  right A btilde-left btilde A+left a B-right B a

theorem comm_apply (a btilde : Mat I R)
    (A B : V →ₗ[R] Mat I R) (v : V) :
    comm a btilde A B v=bracket (A v) btilde+bracket a (B v) := by
  simp [comm,left,right,bracket]
  abel

def transfer (X Z : Mat I R)
    (A B C : V →ₗ[R] Mat I R) : V →ₗ[R] Mat I R :=
  right A Z-left Z A+left X C-right C X+
    right (left Z B) X-right (left X B) Z

theorem transfer_apply (X Z : Mat I R)
    (A B C : V →ₗ[R] Mat I R) (v : V) :
    transfer X Z A B C v=
      CommutatorVariation.transferDelta (A v) (B v) (C v) X Z := by
  simp [transfer,left,right,CommutatorVariation.transferDelta,bracket]
  abel

def first (a b ctilde atilde btilde X Z : Mat I R)
    (A B C : V →ₗ[R] Mat I R) : V →ₗ[R] Mat I R :=
  -comm a ctilde A C+left X (comm b ctilde B C)-
    left Z (comm b atilde B A)

theorem first_apply (a b c X Z : Mat I R) (h : R)
    (A B C : V →ₗ[R] Mat I R) (v : V) :
    first a b (c+h • C v) (a+h • A v) (b+h • B v) X Z A B C v=
      CommutatorVariation.firstNumerator a b c (A v) (B v) (C v) X Z h := by
  simp only [first,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply]
  change -(comm a (c+h • C v) A C v)+
    X*(comm b (c+h • C v) B C v)-
    Z*(comm b (a+h • A v) B A v)=_
  rw [comm_apply,comm_apply,comm_apply]
  rfl

end Brent.Paper2.Residual.LinearOperators
