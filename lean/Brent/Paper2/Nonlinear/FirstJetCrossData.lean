import Brent.Paper2.Nonlinear.FirstJetCoefficient

/-! The original denominator-cleared first-jet cross polynomials.
Definitions are separated from their certificates without changing their names
or expressions. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionWords DonorDivisionPolynomial DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenIndex (k : Fin 2) : Fin 4 := Fin.castLE (by decide : 2≤4) k

def baseOf (p : Base K) (g : Fin 2) : Base K :=
  if g=0 then p else flip p

def signOf (g : Fin 2) : K := if g=0 then 1 else -1

/-- Both reduced blocks are expressed in the upper block's fixed
row/column gauge. The sign in the lower block is essential. -/
def mRed (p : Base K) (h : Fin 4) (g : Fin 2) (i j : Fin 4) : K :=
  signOf g*DonorPolynomial.P (baseOf p g) h i j

def wRed (p : Base K) (h : Fin 4) (g : Fin 2) (i j : Fin 4) : K :=
  signOf g*Wclear (baseOf p g) h i j

def wd (p : Base K) : K := scale p*ratioD p

def tm (p : Base K) : K := 4*p.s*p.r*(p.z+1)*traceM p
def tb (p : Base K) : K := 4*p.s*p.r*(p.z+1)*traceB p

def tw (p : Base K) : K :=
  ∑ i : Fin 4, traceWeight p i*
    (VN p 1 0*Wsum p 0 i+VN p 1 1*Wsum p 1 i)

/-- The trace selector in an unreduced, but inverse-free,
polynomial gauge. This avoids expanding its four interpolated
donor slots when checking all cross entries. -/
def traceN (p : Base K) : K :=
  p.A*cgDen p*tw p+wd p*EtaDivisionData.etaDen p*tb p

def traceD (p : Base K) : K := p.A*wd p*tm p

def etaPart (p : Base K) : M2 (K:=K) := adj (NN p)*Jgraph p*etaNumer p

def scalarClear (p : Base K) : K :=
  p.A^2*(p.z+1)^2*F p*lvN p*wd p*tm p

def evenClear (p : Base K) (h g : Fin 2) (i j : Fin 4) : K :=
  ∑ k : Fin 2, VN p h k*
    (p.A^2*(p.z+1)^2*lvN p*tm p*cgDen p*wRed p (evenIndex k) g i j+
      ((if k=1 then p.A*(p.z+1)^2*lvN p*wd p*tm p*
          EtaDivisionData.etaDen p else 0)-
        p.A*(p.z+1)^2*lvN p*traceN p)*mRed p (evenIndex k) g i j)

def oddClear (p : Base K) (h g : Fin 2) (i j : Fin 4) : K :=
  ∑ k : Fin 2,
    adj (NN p) h k*
      (p.A^2*(p.z+1)^2*F p*tm p*cgDen p*wRed p (oddIndex k) g i j+
        p.A*(p.z+1)*lvN p*traceN p*mRed p (oddIndex k) g i j)-
    F p*wd p*tm p*etaPart p h k*mRed p (oddIndex k) g i j

/-- Denominator-cleared first-order cross entry (source equation in
linear_cross.cpp). The factor graphEntry(1,i)*graphEntry(1,j)
clears the original paired spectral weights. The reference
derivative in the opposite block is retained. -/
def crossPolynomial (p : Base K) (h g : Fin 2) (i j : Fin 4) : K :=
  (graphEntry p 0 i*graphEntry p 1 j-
      graphEntry p 0 j*graphEntry p 1 i)*oddClear p h g i j+
    graphEntry p (oddIndex h) j*
      (graphEntry p 1 i*evenClear p 0 g i j-
        graphEntry p 0 i*evenClear p 1 g i j)-
    graphEntry p (oddIndex h) i*
      (graphEntry p 1 j*evenClear p 0 (1-g) i j-
        graphEntry p 0 j*evenClear p 1 (1-g) i j)

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
