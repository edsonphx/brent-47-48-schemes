import Mathlib.LinearAlgebra.Matrix.Notation

/-! The original two-by-two matrix operations used by the physical graph gauge. -/
namespace Brent.Paper2.Nonlinear.Receiving
variable {K : Type*} [Field K] [DecidableEq K]
abbrev M2 := Matrix (Fin 2) (Fin 2) K
def adj (a : M2 (K:=K)) : M2 (K:=K) := !![a 1 1,-a 0 1;-a 1 0,a 0 0]
def det (a : M2 (K:=K)) : K := a 0 0*a 1 1-a 0 1*a 1 0
def tr (a : M2 (K:=K)) : K := a 0 0+a 1 1
end Brent.Paper2.Nonlinear.Receiving
