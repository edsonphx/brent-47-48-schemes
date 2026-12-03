import Brent.Paper2.Nonlinear.PhysicalSource

/-! The original four donor graph diagonal entries. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetSlots
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphEntry (p : Base K) (h : Fin 4) : Fin 4 → K :=
  let A := p.A; let T := p.T; let z := p.z; let w := p.w
  if h=0 then
    ![-A*w*(A-T)*(z+1)*f p,
      -A*w*(T+1)*(z+1),
      A*z*(z+1)*((T+1)^2*w*(z+2)-4*T),
      A*w*z*(A-T)*(T+1)*(z+1)*(z+2)]
  else if h=1 then
    ![(T+1)*(w+z)*(z+1)*W p,
      (A-T)*(w+z)*(z+1),
      -z*(A-T)*(T+1)*(w+z)*(z+1)*(z+2),
      -z*(z+1)*PhysicalSource.L p]
  else if h=2 then
    ![-A*w*(A+T)*f p,A*w*(T-1),
      -A*z*((T-1)^2*w*(z+2)-4*T*(z+1)^2),
      -A*w*z*(A+T)*(T-1)*(z+2)]
  else
    ![-(T-1)*(w+z)*W p,(A+T)*(w+z),
      -z*(A+T)*(T-1)*(w+z)*(z+2),
      -z*(PhysicalSource.L p+4*A*T*w*(z+2))]


end Brent.Paper2.Nonlinear.Receiving.FirstJetSlots
