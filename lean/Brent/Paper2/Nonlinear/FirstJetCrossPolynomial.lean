import Brent.Paper2.Nonlinear.FirstJetTrace

/-! C195's first-order cross equations in a common integer polynomial
gauge. These expressions use the same source donor polynomials P,
weighted resolvent Wclear, and etaNumer as the odd diagonal
certificates. No interpolation in the six physical variables is
used. The scalar trace denominator is cleared before matrix entries
are compared. -/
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

/-- Denominator-cleared first-order cross entry (C195 equation in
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

/-- The direct numerator agrees exactly with the previously certified
four-slot trace numerator. All scalar variables are formal here. -/
theorem tw_binding (p : Base K) :
    12*tw p=p.s*p.r^2*FirstJetPhysical.TWtotal p := by
  rw [FirstJetPhysical.TWtotal_reorder,tw,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h0 := Wsum_slots p 0 i
  have h1 := Wsum_slots p 1 i
  change 12*Wsum p 0 i=p.s*p.r^2*Wtotal p 0 i at h0
  change 12*Wsum p 1 i=p.s*p.r^2*Wtotal p 1 i at h1
  linear_combination traceWeight p i*VN p 1 0*h0+
    traceWeight p i*VN p 1 1*h1

theorem traceN_binding (p : Base K) :
    12*traceN p=p.s*p.r^2*Ltotal p := by
  rw [traceN,FirstJetPhysical.Ltotal_binding,wd,scale_factor,tb]
  linear_combination (p.A*cgDen p)*tw_binding p

theorem traceD_binding (p : Base K) :
    12*traceD p=p.s*p.r^2*ellDen p := by
  unfold traceD wd tm ellDen
  rw [scale_factor]
  ring

/-- A direct symbolic coefficient check. The certificate is split
by physical entry so that no proof elaboration of a 64-entry matrix
is required. The trace numerator uses only Wclear and the actual
source square root for D. -/
local macro "cross_cert" : tactic =>
  `(tactic| (simp [crossPolynomial,evenClear,oddClear,etaPart,
      traceN,wd,tm,tb,tw,evenIndex,oddIndex,baseOf,signOf,mRed,wRed,
      Wsum,Wclear,traceWeight,traceM,traceB,m,graphEntry,Jgraph,
      D_slots,FirstJetSlots.dslot,
      FirstJetSlots.slot,FirstJetSlots.ratioN,FirstJetSlots.ratioD,
      RulingDeterminant.ratioNum,RulingDeterminant.ratioDen,
      ellN,alphaN,betaN,aN,bN,xN,DonorDivisionPolynomial.scale,
      cgDen,VN,NN,adj,F,lvN,hn,dn,BN,ON,tr,det,
      etaNumer,EtaDivisionData.f10P,EtaDivisionData.f16P,
      EtaDivisionData.f17P,EtaDivisionData.f18P,
      EtaDivisionData.f10Terms,EtaDivisionData.f16Terms,
      EtaDivisionData.f17Terms,EtaDivisionData.f18Terms,
      EtaDivisionData.value,
      RulingDeterminant.pp,RulingDeterminant.qq,RulingDeterminant.pqPlus,
      RulingDeterminant.pqMinus,RulingDeterminant.wSquare,
      RulingDeterminant.j5,RulingDeterminant.j6,RulingDeterminant.j12,
      RulingDeterminant.j13,
      JRed,L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,
      DonorPolynomial.smallH1,DonorPolynomial.graphPoly,
      flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      Fin.sum_univ_succ,Fin.prod_univ_succ,List.map_cons,List.sum_cons] <;> ring))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_000 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_001 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_002 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_003 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 0 3=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_010 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_011 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_012 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_013 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 1 3=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_020 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_021 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_022 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_023 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 2 3=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_030 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_031 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_032 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_033 (p : Base K) (g : Fin 2) :
    crossPolynomial p 0 g 3 3=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_100 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_101 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_102 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_103 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 0 3=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_110 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_111 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_112 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_113 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 1 3=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_120 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_121 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_122 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_123 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 2 3=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_130 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 0=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_131 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 1=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_132 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 2=0 := by
  fin_cases g <;> cross_cert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cert_133 (p : Base K) (g : Fin 2) :
    crossPolynomial p 1 g 3 3=0 := by
  fin_cases g <;> cross_cert

theorem cross_zero (p : Base K) (h g : Fin 2) (i j : Fin 4) :
    crossPolynomial p h g i j=0 := by
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    first | exact cert_000 p g
    | exact cert_001 p g
    | exact cert_002 p g
    | exact cert_003 p g
    | exact cert_010 p g
    | exact cert_011 p g
    | exact cert_012 p g
    | exact cert_013 p g
    | exact cert_020 p g
    | exact cert_021 p g
    | exact cert_022 p g
    | exact cert_023 p g
    | exact cert_030 p g
    | exact cert_031 p g
    | exact cert_032 p g
    | exact cert_033 p g
    | exact cert_100 p g
    | exact cert_101 p g
    | exact cert_102 p g
    | exact cert_103 p g
    | exact cert_110 p g
    | exact cert_111 p g
    | exact cert_112 p g
    | exact cert_113 p g
    | exact cert_120 p g
    | exact cert_121 p g
    | exact cert_122 p g
    | exact cert_123 p g
    | exact cert_130 p g
    | exact cert_131 p g
    | exact cert_132 p g
    | exact cert_133 p g

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPolynomial
