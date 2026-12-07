import Brent.Paper2.Nonlinear.SourceAlternatingGraphRelations
import Brent.Paper2.Nonlinear.ReducedSourceRowFactors

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def graphLeft (b : Base K) (i : Fin 4) : K :=
  -pairingRow b i *
    (cgDen b*receiverDiagonal b 1 i*rowDiagonal b 0 i-
      cgNum b*receiverDiagonal b 1 i*rowDiagonal b 1 i+
      cgDen b*receiverDiagonal b 0 i*rowDiagonal b 1 i)

def graphRight (b : Base K) (j : Fin 4) : K :=
  -pairingColumn b j *
    (cgDen b*rowDiagonal b 1 j*donorDiagonal b 0 j-
      cgNum b*rowDiagonal b 1 j*donorDiagonal b 1 j+
      cgDen b*rowDiagonal b 0 j*donorDiagonal b 1 j)

def graphLeftValue (b : Base K) : K :=
  pairingScalar b*(b.A-b.T)*(b.T+1)*(b.z+2)*
    ((b.w+b.z)*L b-cgNum b)

def graphRightValue (b : Base K) : K :=
  pairingScalar b*(b.A-b.T)*(b.T+1)*b.z*(b.w+b.z)*L b

theorem graph_trace_short (b : Base K) :
    b.A*b.w*f b+(b.w+b.z)*W b=b.z*G b := by
  linear_combination b.w*(graph_f_W b)-b.z*(graph_G_W b)

theorem graph_cg_donor (b : Base K) :
    cgNum b=b.z*L b+b.w*(b.z+2)*
      ((b.A-b.T)^2*(b.w+b.z)-b.A*(b.T+1)^2*b.w) := by
  simp [cgNum,L]
  ring

theorem graph_cg_receiver (b : Base K) :
    cgNum b=(b.w+b.z)*(b.z+2)*
      ((b.A-b.T)^2*(b.w+b.z)-b.A*(b.T+1)^2*b.w)+
        b.A*b.z*((b.T+1)^2*b.w*(b.z+2)-4*b.T) := by
  simp [cgNum]
  ring

theorem graphLeft_value (b : Base K) (i : Fin 4) :
    graphLeft b i=graphLeftValue b := by
  fin_cases i
  · simp [graphLeft,graphLeftValue,pairingRow,pairingScalar,
      receiverDiagonal,rowDiagonal,cgDen]
    linear_combination
      (b.w^2*G b*(b.w+b.z)*(b.z+1)*(b.z+2)^2*(b.A-b.T)*(b.T+1))*
        (graph_cg_receiver b)+
      (b.w*b.z*(b.w+b.z)*(b.z+2)^2*G b*(b.z+1)*(b.A-b.T)*(b.T+1))*
        (graph_cg_L b)
  · simp [graphLeft,graphLeftValue,pairingRow,pairingScalar,
      receiverDiagonal,rowDiagonal,cgDen]
    linear_combination
      (b.w*(b.w+b.z)^2*(b.z+1)*(b.z+2)^2*(b.A-b.T)*(b.T+1))*
        (graph_product b)-
      (b.w*(b.w+b.z)*(b.z+1)*(b.z+2)^2*(b.A-b.T)*(b.T+1)*cgNum b)*
        (graph_trace_short b)
  · simp [graphLeft,graphLeftValue,pairingRow,pairingScalar,
      receiverDiagonal,rowDiagonal,cgDen]
    ring
  · simp [graphLeft,graphLeftValue,pairingRow,pairingScalar,
      receiverDiagonal,rowDiagonal,cgDen]
    linear_combination
      (b.w*b.z*(b.w+b.z)*(b.z+2)^2*G b*(b.z+1)*(b.A-b.T)*(b.T+1))*
        (graph_cg_L b)

theorem graphRight_value (b : Base K) (j : Fin 4) :
    graphRight b j=graphRightValue b := by
  fin_cases j
  · simp [graphRight,graphRightValue,pairingColumn,pairingScalar,
      donorDiagonal,rowDiagonal,cgDen]
    linear_combination
      (b.w*b.z*(b.w+b.z)^2*(b.z+2)*(b.z+1)*(b.A-b.T)*(b.T+1))*
        (graph_product b)
  · simp [graphRight,graphRightValue,pairingColumn,pairingScalar,
      donorDiagonal,rowDiagonal,cgDen]
    linear_combination
      (b.w*b.z*(b.w+b.z)^2*(b.z+2)*G b*(b.z+1)*(b.A-b.T)*(b.T+1))*
        (graph_cg_donor b)
  · simp [graphRight,graphRightValue,pairingColumn,pairingScalar,
      donorDiagonal,rowDiagonal,cgDen]
    linear_combination
      (b.w*b.z^2*(b.w+b.z)*(b.z+2)*G b*(b.z+1)*(b.A-b.T)*(b.T+1))*
        (graph_cg_L b)
  · simp [graphRight,graphRightValue,pairingColumn,pairingScalar,
      donorDiagonal,rowDiagonal,cgDen]
    ring

theorem graph_value_sum (b : Base K) :
    graphLeftValue b+graphRightValue b=pairingScalar b*graphScalar b := by
  unfold graphLeftValue graphRightValue graphScalar
  ring

end Brent.Paper2.Nonlinear.SourceAlternating
