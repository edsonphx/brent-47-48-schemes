import Brent.Paper2.Nonlinear.SourceAlternatingGraphRelations

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def pairingWeight (b : Base K) : M4 (K := K) :=
  let e := b.z*(b.z+2)
  !![0,0,b.w*G b,(b.w+b.z)*G b;
    0,0,b.w,b.w+b.z;
    e*(b.w+b.z),e*(b.w+b.z)*G b,0,0;
    e*b.w,e*b.w*G b,0,0]

def crossWeight (b : Base K) : M4 (K := K) :=
  let D := b.A-b.T; let E := b.T+1
  !![0,0,E,-D; 0,0,D,b.A*E; E,D,0,0; -D,b.A*E,0,0]

def squareWeight (b : Base K) : M4 (K := K) :=
  let D := b.A-b.T; let E := b.T+1
  !![0,0,0,-E; 0,0,0,-D; 0,0,0,0; -E,-D,0,0]

theorem rd_core (b : Base K) (i j : Fin 4) :
    rd b i j=core b i j*pairingWeight b i j := by
  fin_cases i <;> fin_cases j <;>
    simp [rd,core,pairingWeight,SkewProduct.skew] <;> ring <;> simp

theorem cross_core (b : Base K) (i j : Fin 4) :
    crossCorrection b i j=core b i j*crossWeight b i j := by
  fin_cases i <;> fin_cases j <;>
    simp [crossCorrection,core,crossWeight,SkewProduct.skew] <;> ring <;> simp

theorem square_core (b : Base K) (i j : Fin 4) :
    squareCorrection b i j=core b i j*squareWeight b i j := by
  fin_cases i <;> fin_cases j <;>
    simp [squareCorrection,core,squareWeight,SkewProduct.skew] <;> ring <;> simp

def graphCore (b : Base K) (i j : Fin 4) : K :=
  pairingWeight b i j*
    (cgDen b*receiverDiagonal b 1 i*donorDiagonal b 0 j-
      cgNum b*receiverDiagonal b 1 i*donorDiagonal b 1 j+
      cgDen b*receiverDiagonal b 0 i*donorDiagonal b 1 j)+
    4*b.A*b.T*pairingScalar b*(cgDen b*crossWeight b i j-cgNum b*squareWeight b i j)

end Brent.Paper2.Nonlinear.SourceAlternating
