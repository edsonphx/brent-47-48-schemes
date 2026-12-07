import Brent.Paper2.Nonlinear.PhysicalSource

/-! The original five positive-degree cross monomials and their matrix
evaluation, separated from rank witnesses and nonlinear reduction proofs.
The qualified definitions, monomial order and matrix normalization are
unchanged.
-/
namespace Brent.Paper2.Nonlinear.CrossCoefficient
variable {R : Type*} [CommRing R]

def mon (c d : R) (k : Fin 5) : R := ![c,d,c*c,c*d,d*d] k

end Brent.Paper2.Nonlinear.CrossCoefficient

namespace Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evalFive (a : Fin 5 → M8 (K:=K)) (c d : K) : M8 (K:=K) :=
  ∑ k : Fin 5, CrossCoefficient.mon c d k • a k

end Brent.Paper2.Nonlinear.Receiving.ActualCrossReduction
