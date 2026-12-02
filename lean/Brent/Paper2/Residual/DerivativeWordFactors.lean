import Brent.Paper2.Spectral.BlockDilation
import Mathlib.Data.Matrix.Basis

/-! Shared factors in the original residual derivative. When its input
variation is supported at one matrix entry, the first equation has four
rank-one terms and the second has three. No reference inverse or rank
hypothesis is used by these identities. -/
namespace Brent.Paper2.Residual.DerivativeWordFactors
open Spectral
set_option Elab.async false

section Words
variable {A : Type*} [Ring A]

def leftFactor (a b c X Z U V W : A) : Fin 4 → A :=
  ![(Z*b-c)*U+(X*c-Z*a)*V+(a-X*b)*W,
    U-X*V, X*W-Z*U, Z*V-W]

theorem first_equation (a b c X Z U V W E Y : A) :
    (bracket (U*E*Y) c+bracket a (W*E*Y))-
      X*(bracket (V*E*Y) c+bracket b (W*E*Y))+
      Z*(bracket (V*E*Y) a+bracket b (U*E*Y)) =
    leftFactor a b c X Z U V W 0*E*Y+
      leftFactor a b c X Z U V W 1*E*(Y*c)+
      leftFactor a b c X Z U V W 2*E*(Y*b)+
      leftFactor a b c X Z U V W 3*E*(Y*a) := by
  dsimp [leftFactor, bracket]
  noncomm_ring

theorem second_equation (a b c X Z U V W E Y : A) :
    bracket (U*E*Y) Z+bracket X (W*E*Y)+
      Z*(V*E*Y)*X-X*(V*E*Y)*Z =
    leftFactor a b c X Z U V W 1*E*(Y*Z)+
      leftFactor a b c X Z U V W 2*E*Y+
      leftFactor a b c X Z U V W 3*E*(Y*X) := by
  dsimp [leftFactor, bracket]
  noncomm_ring

end Words

section Matrices
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem normalized_single (w0 w1 : R) (a E Y : Matrix I I R) :
    (w1 • E-a*(w0 • E))*Y=(w1 • (1 : Matrix I I R)-w0 • a)*E*Y := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul]

theorem single_entry (A B : Matrix I I R) (r c i j : I) :
    (A*(Matrix.single r c (1 : R) : Matrix I I R)*B) i j=A i r*B c j := by
  simp [Matrix.mul_apply, Matrix.single, ite_and]

end Matrices
end Brent.Paper2.Residual.DerivativeWordFactors
