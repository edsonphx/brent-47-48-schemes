import Brent.Paper2.Nonlinear.FirstJetSlots

/-! The four generic odd-diagonal identities of the original
odd-jet/jet_fast.cpp verifier. All denominators have been cleared
in the reduced gauge. The original four donor monomials remain
separate, leaving four graph-only integer polynomial identities
for each physical diagonal column.

No specialization of A,T,z,w, no modular vanishing and no cubic
root assumption occur in these coefficient checks. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCoefficient

open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionWords DonorDivisionPolynomial
open FirstJetSlots
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def traceWeight (p : Base K) : Fin 4 → K :=
  ![p.z*(p.A-p.T)*(p.z+2)*PhysicalSource.L p,
    p.z*(p.T+1)*W p*PhysicalSource.L p*(p.z+2),
    -(W p*PhysicalSource.L p),
    -(p.z+2)*(p.w+p.z)*(p.A-p.T)*(p.T+1)*W p]

def traceCommon (p : Base K) : K :=
  p.z*(p.A-p.T)*(p.T+1)*(p.w+p.z)*(p.z+1)*(p.z+2)*W p*PhysicalSource.L p

theorem trace_weight_binding (p : Base K) (i : Fin 4) :
    traceWeight p i*graphEntry p 1 i=traceCommon p := by
  fin_cases i <;> simp [traceWeight,traceCommon,graphEntry] <;> ring

def traceM (p : Base K) : K :=
  ∑ i : Fin 4, traceWeight p i*(VN p 1 0*m p 0 i+VN p 1 1*m p 1 i)

def traceB (p : Base K) : K :=
  ∑ i : Fin 4, traceWeight p i*VN p 1 1*m p 1 i

def traceW (p : Base K) (j : Fin 4) : K :=
  ∑ i : Fin 4, traceWeight p i*
    (VN p 1 0*wslot p 0 i j+VN p 1 1*wslot p 1 i j)

def ellNum (p : Base K) (j : Fin 4) : K :=
  p.A*cgDen p*traceW p j+
    48*(p.z+1)*scale0 p*ratioD p*dslot p j*traceB p

def ellDen (p : Base K) : K :=
  48*p.A*(p.z+1)*scale0 p*ratioD p*traceM p

def Jgraph (p : Base K) : M2 (K:=K) := !![0,-p.A;1,0]

def kWeight (p : Base K) (i : Fin 4) (h : Fin 2) : K :=
  graphEntry p 3 i*adj (NN p) 0 h-graphEntry p 2 i*adj (NN p) 1 h

def etaWeight (p : Base K) (i j : Fin 4) (h : Fin 2) : K :=
  let Y:=adj (NN p)*Jgraph p*etaSlot p j
  graphEntry p 3 i*Y 0 h-graphEntry p 2 i*Y 1 h

def oddIndex (h : Fin 2) : Fin 4 := Fin.ofNat 4 (h.val+2)

def sumM (p : Base K) (i : Fin 4) : K :=
  ∑ h : Fin 2,kWeight p i h*m p (oddIndex h) i

def sumW (p : Base K) (i j : Fin 4) : K :=
  ∑ h : Fin 2,kWeight p i h*wslot p (oddIndex h) i j

def sumEta (p : Base K) (i j : Fin 4) : K :=
  ∑ h : Fin 2,etaWeight p i j h*m p (oddIndex h) i

/-- Six times the numerator of the original graph coefficient,
with the common factor 6 A (z+1) removed. The eta coefficient
functions already include the factor six from etaProjection. -/
def coefficient (p : Base K) (i j : Fin 4) : K :=
  p.A^2*(p.z+1)*F p*cgDen p*traceM p*sumW p i j+
  p.A*lvN p*ellNum p j*sumM p i-
  8*F p*scale0 p*ratioD p*traceM p*sumEta p i j

/-- Clear the graph denominators before collecting in the four donor
slots. All functions here are evaluations of actual reduced words. -/
def Wtotal (p : Base K) (h i : Fin 4) : K :=
  ∑ j : Fin 4,slot p j*wslot p h i j

def Ltotal (p : Base K) : K :=
  ∑ j : Fin 4,slot p j*ellNum p j

def Ytotal (p : Base K) (i : Fin 4) (h : Fin 2) : K :=
  ∑ j : Fin 4,slot p j*etaWeight p i j h

def total (p : Base K) (i : Fin 4) : K :=
  p.A^2*(p.z+1)*F p*cgDen p*traceM p*
    (∑ h : Fin 2,kWeight p i h*Wtotal p (oddIndex h) i)+
  p.A*lvN p*Ltotal p*sumM p i-
  8*F p*scale0 p*ratioD p*traceM p*
    (∑ h : Fin 2,Ytotal p i h*m p (oddIndex h) i)

theorem total_coefficient (p : Base K) (i : Fin 4) :
    total p i=∑ j : Fin 4,slot p j*coefficient p i j := by
  simp [total,coefficient,Wtotal,Ltotal,Ytotal,sumW,sumEta,sumM,
    Fin.sum_univ_succ] <;> ring

end Brent.Paper2.Nonlinear.Receiving.FirstJetCoefficient
