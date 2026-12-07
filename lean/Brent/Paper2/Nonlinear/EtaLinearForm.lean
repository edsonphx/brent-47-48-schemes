import Brent.Paper2.Nonlinear.EtaNumeratorPolynomials

/-! The original eta linear expression in the physical source coordinates. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetTraceEta
open PhysicalSource DonorDivisionPolynomial
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def etaLinearForm (p : Base K) : K :=
  p.A*(p.z+1)^2*EtaDivisionData.etaDen p+
    etaNumer p 0 1-p.A*etaNumer p 1 0


end Brent.Paper2.Nonlinear.Receiving.FirstJetTraceEta
