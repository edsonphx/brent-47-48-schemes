import Brent.Paper2.Nonlinear.OrderedFactorTheorem
import Brent.Paper2.Nonlinear.OriginalFrames
import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.MarkedGraph
import Brent.Paper2.Nonlinear.OriginalTotal

/-! Exact diagonal gauges in verify_marked_base.py. Both pencils use the same two-sided fixed sign conjugation. All comparisons retain c as an independent
fifth modulus, not as a sample on the graph curve. -/
namespace Brent.Paper2.Nonlinear.OriginalTotal
open scoped BigOperators
open OriginalFrames PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def diagonalG (A T s r : K) (i : Fin 8) : K :=
  (![A+1,1,(A+1)*(s+r),T*(A+1)*(s+r)] : Fin 4 → K) (Fin.ofNat 4 i.val)
def diagonalC (c : K) (i : Fin 8) : K :=
  if i.val%4<2 then 1 else c
def sign (i : Fin 8) : K := if i.val<6 then 1 else -1
/-- Legacy slice sign, retained solely for the regression audit. -/
def upperSign (h : Fin 4) (j : Fin 8) : K :=
  if h.val<2 then 1 else PhysicalSource.columnSign (Fin.ofNat 4 j.val)

def gaugedUpper (A T s r c : K) (h : Fin 4) : M8 (K:=K) :=
  fun i j => diagonalG A T s r i *
    pencil (graphModuli A T s r c) 0 h i j /
    (diagonalG A T s r j*diagonalC c j)*sign i*sign j

def gaugedLower (A T s r c : K) (h : Fin 4) : M8 (K:=K) :=
  fun i j => diagonalG A T s r i *
    pencil (graphModuli A T s r c) 1 h i j /
    (diagonalG A T s r j*diagonalC c j)*sign i*sign j

structure GaugeOpen (A T s r c : K) : Prop where
  A : A≠0
  T : T≠0
  A1 : A+1≠0
  s : s≠0
  r : r≠0
  sr : s+r≠0
  sr1 : 1+s*r≠0
  k : A+T^2≠0
  c : c≠0

theorem graph_d (A T s r c : K) (u : GaugeOpen A T s r c) :
    OriginalFrames.d (graphModuli A T s r c)= -2*A*r*s/(A+1) := by
  simp [OriginalFrames.d,graphModuli]
  field_simp [u.A1] <;> ring
theorem graph_e (A T s r c : K) (u : GaugeOpen A T s r c) :
    OriginalFrames.e (graphModuli A T s r c)=2*A*r*(r+s)/(A+1) := by
  simp [OriginalFrames.e,graphModuli]
  field_simp [u.A1] <;> ring
theorem graph_n (A T s r c : K) (u : GaugeOpen A T s r c) :
    OriginalFrames.n (graphModuli A T s r c)=
      -8*A^2*r^2*s^2*(A+T^2)/(A+1)^3 := by
  simp [OriginalFrames.n,graph_d A T s r c u,graphModuli]
  field_simp [u.A1,u.r] <;> ring

end Brent.Paper2.Nonlinear.OriginalTotal
