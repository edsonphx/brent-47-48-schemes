import Brent.Paper2.Nonlinear.SourceAlternatingCore
import Brent.Paper2.Nonlinear.ReducedSourcePairing

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
open ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def receiverDiagonal (b : Base K) (h : Fin 2) : Fin 4 → K :=
  let A := b.A; let T := b.T; let z := b.z; let w := b.w
  if h=0 then
    ![(w+z)*(z+2)*(A-T),-(T+1)*(w+z)*(z+2)*A*W b,
      L b,-(T+1)*(w+z)*(z+2)*A*(A-T)]
  else
    ![(T+1)*(z+2)*w,-f b*(z+2)*w*A*(A-T),
      (T+1)*(z+2)*w*(A-T),-A*((T+1)^2*w*(z+2)-4*T)]

def donorDiagonal (b : Base K) (h : Fin 2) : Fin 4 → K :=
  let A := b.A; let T := b.T; let z := b.z; let w := b.w
  if h=0 then
    ![-A*w*(A-T)*(z+1)*f b,-A*w*(T+1)*(z+1),
      A*z*(z+1)*((T+1)^2*w*(z+2)-4*T),
      A*w*z*(A-T)*(T+1)*(z+1)*(z+2)]
  else
    ![(T+1)*(w+z)*(z+1)*W b,(A-T)*(w+z)*(z+1),
      -z*(A-T)*(T+1)*(w+z)*(z+1)*(z+2),-z*(z+1)*L b]

def pairingColumn (b : Base K) : Fin 4 → K :=
  let F := b.w*b.z*(b.w+b.z)*(b.z+2)
  ![F,F*G b,b.z*b.w*G b,b.z*(b.w+b.z)*G b]

def pairingRow (b : Base K) : Fin 4 → K :=
  let z := b.z; let w := b.w
  ![w*G b*(w+z)*(z+1)*(z+2),w*(w+z)*(z+1)*(z+2),
    z*(z+2)*(w+z)*G b*(z+1),z*(z+2)*w*G b*(z+1)]

def pairingScalar (b : Base K) : K :=
  b.w*b.z*(b.w+b.z)*(b.z+2)*G b*(b.z+1)

def sourceRow (b : Base K) (h : Fin 2) : M4 (K := K) :=
  if h=0 then row0 b else row1 b

def graphTerm (b : Base K) (h k : Fin 2) : M4 (K := K) :=
  -(sourceRow b h*Matrix.diagonal (pairingColumn b*donorDiagonal b k))+
    Matrix.diagonal (receiverDiagonal b h*pairingRow b)*(sourceRow b k).transpose+
    Matrix.diagonal (receiverDiagonal b h)*rd b*Matrix.diagonal (donorDiagonal b k)

def graphScalar (b : Base K) : K :=
  (b.A-b.T)*(b.T+1)*
    (2*(b.z+1)*(b.w+b.z)*L b-cgNum b*(b.z+2))

def weightedGraph (b : Base K) : M4 (K := K) :=
  cgDen b • graphTerm b 1 0-cgNum b • graphTerm b 1 1+
    cgDen b • graphTerm b 0 1+
    (4*b.A*b.T*pairingScalar b) •
      (cgDen b • crossCorrection b-cgNum b • squareCorrection b)

end Brent.Paper2.Nonlinear.SourceAlternating
