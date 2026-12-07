import Brent.Paper2.Nonlinear.DonorPencilPolynomialData
import Brent.Paper2.Spectral.CanonicalTargets

/-! The original donor cofactor words, independently of their commutation proofs. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial
open PhysicalSource
open Spectral.CanonicalTargets (adj4 adj4_eq)
variable {K : Type*} [Field K] [CharZero K]

def next (b : Base K) (h : Fin 4) : Base K :=
  if h.val<2 then b else flip b

def word (b : Base K) (h k : Fin 4) : M4 (K := K) :=
  P b h*adj4 (P (next b h) 1)*P (next b h) k

end Brent.Paper2.Nonlinear.DonorPolynomial
