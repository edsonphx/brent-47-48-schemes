import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! The independent graph coefficients needed by the even alternating
pairing.  These are exact four-variable rational identities in A,T,z,w;
the source mixing parameters s,r never enter their normalization. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def evenPairingCoefficient (A T : K) (X Y U V : Fin 4 → K) : Fin 20 → K :=
  ![-4*A^2*T^2*(V 1) - 4*A^2*T*(U 0) - 4*A^2*T*(V 1) - 4*A^2*T*(Y 1) - A^2*T - A^2 - 4*A*T^3*(U
    0) - A*T^3 + 4*A*T^2*(U 0) - 4*A*T^2*(V 1) + 4*A*T^2*(X 0) + 4*A*T^2*(Y 1) - 4*A*T*(V 1) +
    4*A*T*(X 0) - 4*A*T*(Y 1) + A*T + 4*T^4*(U 0) + 4*T^4*(X 0) + T^4 + 4*T^3*(X 0) + T^3 +
    4*T^2*(Y 1),
    16*A^2*(U 0)*(V 2) - 4*A^2*(U 0) + 4*A^2*(V 2) - A^2 + 4*A*T*(U 0) + 4*A*T*(X 0) + A*T +
    16*A*(U 0)*(V 2) + 4*A*(V 2) + 16*A*(X 0)*(Y 2) + 4*A*(X 0) + 16*(X 0)*(Y 2),
    16*A^2*T^2*(U 0)*(V 2) - 4*A^2*T*(U 0) + 4*A^2*T*(V 2) - A^2 + 16*A*T^2*(U 0)*(V 2) +
    4*A*T^2*(U 0) + 16*A*T^2*(X 0)*(Y 2) + 4*A*T^2*(X 0) + 4*A*T*(V 2) + 4*A*T*(X 0) + A*T +
    16*T^2*(X 0)*(Y 2),
    16*A^2*T*(U 0)*(V 3) - 4*A^2*T*(U 0) - A^2*T - 4*A^2*(Y 3) - A^2 + 16*A*T^3*(U 0)*(V 3) +
    4*A*T^2*(U 0) + 4*A*T^2*(X 0) - 4*A*T^2*(Y 3) + 16*A*T*(X 0)*(Y 3) + 4*A*T*(X 0) + 16*T^3*(X
    0)*(Y 3),
    16*A^2*(U 0)*(V 3) + 16*A*T^2*(U 0)*(V 3) + 4*A*T*(U 0) + 16*A*(X 0)*(Y 3) + 4*A*(Y 3) -
    4*T^2*(U 0) + 16*T^2*(X 0)*(Y 3) - 4*T^2*(X 0) + 4*T^2*(Y 3) - T^2 - 4*T*(X 0) - T,
    4*A^2*T^2*(U 1) + 4*A^2*T*(U 1) + 4*A^2*T*(V 0) + 4*A^2*T*(X 1) + A^2*T + A^2 + 4*A*T^3*(V
    0) + A*T^3 + 4*A*T^2*(U 1) - 4*A*T^2*(V 0) - 4*A*T^2*(X 1) - 4*A*T^2*(Y 0) + 4*A*T*(U 1) +
    4*A*T*(X 1) - 4*A*T*(Y 0) - A*T - 4*T^4*(V 0) - 4*T^4*(Y 0) - T^4 - 4*T^3*(Y 0) - T^3 -
    4*T^2*(X 1),
    16*A^3*(U 1)*(V 2) + 4*A^2*T*(U 1) + 32*A^2*(U 1)*(V 2) + 4*A^2*(U 1) - 4*A^2*(V 2) +
    16*A^2*(X 1)*(Y 2) + 4*A^2*(X 1) - 4*A*T^2*(V 2) + 4*A*T*(U 1) - 4*A*T*(X 1) - A*T + 16*A*(U
    1)*(V 2) + 4*A*(U 1) - 4*A*(V 2) + 32*A*(X 1)*(Y 2) + 4*A*(X 1) - A - T^3 - 4*T^2*(V 2) -
    T^2 - 4*T*(X 1) + 16*(X 1)*(Y 2),
    16*A^3*T^2*(U 1)*(V 2) - 4*A^3*T^2*(U 1) - 4*A^3*T*(U 1) + 4*A^3*T*(V 2) - 4*A^3*T*(X 1) -
    A^3*T - A^3 + 4*A^2*T^3*(V 2) - A^2*T^3 + 32*A^2*T^2*(U 1)*(V 2) - 4*A^2*T^2*(U 1) +
    16*A^2*T^2*(X 1)*(Y 2) + 4*A^2*T^2*(X 1) - A^2*T^2 - 4*A^2*T*(U 1) + 4*A^2*T*(V 2) -
    4*A^2*T*(X 1) + 4*A*T^3*(V 2) + 16*A*T^2*(U 1)*(V 2) + 32*A*T^2*(X 1)*(Y 2) + 4*A*T^2*(X 1)
    + 16*T^2*(X 1)*(Y 2),
    16*A^3*T*(U 1)*(V 3) + 16*A^2*T^3*(U 1)*(V 3) + 4*A^2*T^2*(U 1) + 16*A^2*T*(U 1)*(V 3) +
    4*A^2*T*(U 1) + 16*A^2*T*(X 1)*(Y 3) + 4*A^2*T*(X 1) + 4*A^2*(Y 3) + A^2 + 16*A*T^3*(U 1)*(V
    3) + 16*A*T^3*(X 1)*(Y 3) + 4*A*T^2*(U 1) - 4*A*T^2*(X 1) + 8*A*T^2*(Y 3) + A*T^2 + 4*A*T*(U
    1) + 16*A*T*(X 1)*(Y 3) + 4*A*T*(X 1) - A*T + 4*T^4*(Y 3) + 16*T^3*(X 1)*(Y 3) - T^3 -
    4*T^2*(X 1),
    16*A^3*(U 1)*(V 3) + 16*A^2*T^2*(U 1)*(V 3) + 4*A^2*T^2*(U 1) + 4*A^2*T*(U 1) + 4*A^2*T*(X
    1) + A^2*T + 16*A^2*(U 1)*(V 3) + 16*A^2*(X 1)*(Y 3) + 4*A^2*(Y 3) + A*T^3 + 16*A*T^2*(U
    1)*(V 3) + 4*A*T^2*(U 1) + 16*A*T^2*(X 1)*(Y 3) - 4*A*T^2*(X 1) + 8*A*T^2*(Y 3) - A*T^2 +
    4*A*T*(U 1) + 4*A*T*(X 1) + 16*A*(X 1)*(Y 3) + 4*T^4*(Y 3) - T^4 + 16*T^2*(X 1)*(Y 3) -
    4*T^2*(X 1),
    16*A^2*(U 2)*(V 0) + 4*A^2*(U 2) - 4*A^2*(V 0) - A^2 + 4*A*T*(V 0) + 4*A*T*(Y 0) + A*T +
    16*A*(U 2)*(V 0) + 4*A*(U 2) + 16*A*(X 2)*(Y 0) + 4*A*(Y 0) + 16*(X 2)*(Y 0),
    16*A^2*T^2*(U 2)*(V 0) + 4*A^2*T*(U 2) - 4*A^2*T*(V 0) - A^2 + 16*A*T^2*(U 2)*(V 0) +
    4*A*T^2*(V 0) + 16*A*T^2*(X 2)*(Y 0) + 4*A*T^2*(Y 0) + 4*A*T*(U 2) + 4*A*T*(Y 0) + A*T +
    16*T^2*(X 2)*(Y 0),
    16*A^3*(U 2)*(V 1) + 4*A^2*T*(V 1) + 32*A^2*(U 2)*(V 1) - 4*A^2*(U 2) + 4*A^2*(V 1) +
    16*A^2*(X 2)*(Y 1) + 4*A^2*(Y 1) - 4*A*T^2*(U 2) + 4*A*T*(V 1) - 4*A*T*(Y 1) - A*T + 16*A*(U
    2)*(V 1) - 4*A*(U 2) + 4*A*(V 1) + 32*A*(X 2)*(Y 1) + 4*A*(Y 1) - A - T^3 - 4*T^2*(U 2) -
    T^2 - 4*T*(Y 1) + 16*(X 2)*(Y 1),
    16*A^3*T^2*(U 2)*(V 1) - 4*A^3*T^2*(V 1) + 4*A^3*T*(U 2) - 4*A^3*T*(V 1) - 4*A^3*T*(Y 1) -
    A^3*T - A^3 + 4*A^2*T^3*(U 2) - A^2*T^3 + 32*A^2*T^2*(U 2)*(V 1) - 4*A^2*T^2*(V 1) +
    16*A^2*T^2*(X 2)*(Y 1) + 4*A^2*T^2*(Y 1) - A^2*T^2 + 4*A^2*T*(U 2) - 4*A^2*T*(V 1) -
    4*A^2*T*(Y 1) + 4*A*T^3*(U 2) + 16*A*T^2*(U 2)*(V 1) + 32*A*T^2*(X 2)*(Y 1) + 4*A*T^2*(Y 1)
    + 16*T^2*(X 2)*(Y 1),
    -4*A*T*(U 2) + A*T + 4*A*(Y 3) + A + 4*T^2*(Y 3) - T^2 - 4*T*(U 2) - T,
    16*A^2*T*(U 3)*(V 0) - 4*A^2*T*(V 0) - A^2*T - 4*A^2*(X 3) - A^2 + 16*A*T^3*(U 3)*(V 0) +
    4*A*T^2*(V 0) - 4*A*T^2*(X 3) + 4*A*T^2*(Y 0) + 16*A*T*(X 3)*(Y 0) + 4*A*T*(Y 0) + 16*T^3*(X
    3)*(Y 0),
    16*A^2*(U 3)*(V 0) + 16*A*T^2*(U 3)*(V 0) + 4*A*T*(V 0) + 16*A*(X 3)*(Y 0) + 4*A*(X 3) -
    4*T^2*(V 0) + 16*T^2*(X 3)*(Y 0) + 4*T^2*(X 3) - 4*T^2*(Y 0) - T^2 - 4*T*(Y 0) - T,
    16*A^3*T*(U 3)*(V 1) + 16*A^2*T^3*(U 3)*(V 1) + 4*A^2*T^2*(V 1) + 16*A^2*T*(U 3)*(V 1) +
    4*A^2*T*(V 1) + 16*A^2*T*(X 3)*(Y 1) + 4*A^2*T*(Y 1) + 4*A^2*(X 3) + A^2 + 16*A*T^3*(U 3)*(V
    1) + 16*A*T^3*(X 3)*(Y 1) + 4*A*T^2*(V 1) + 8*A*T^2*(X 3) - 4*A*T^2*(Y 1) + A*T^2 + 4*A*T*(V
    1) + 16*A*T*(X 3)*(Y 1) + 4*A*T*(Y 1) - A*T + 4*T^4*(X 3) + 16*T^3*(X 3)*(Y 1) - T^3 -
    4*T^2*(Y 1),
    16*A^3*(U 3)*(V 1) + 16*A^2*T^2*(U 3)*(V 1) + 4*A^2*T^2*(V 1) + 4*A^2*T*(V 1) + 4*A^2*T*(Y
    1) + A^2*T + 16*A^2*(U 3)*(V 1) + 16*A^2*(X 3)*(Y 1) + 4*A^2*(X 3) + A*T^3 + 16*A*T^2*(U
    3)*(V 1) + 4*A*T^2*(V 1) + 16*A*T^2*(X 3)*(Y 1) + 8*A*T^2*(X 3) - 4*A*T^2*(Y 1) - A*T^2 +
    4*A*T*(V 1) + 4*A*T*(Y 1) + 16*A*(X 3)*(Y 1) + 4*T^4*(X 3) - T^4 + 16*T^2*(X 3)*(Y 1) -
    4*T^2*(Y 1),
    -4*A*T*(V 2) + A*T + 4*A*(X 3) + A + 4*T^2*(X 3) - T^2 - 4*T*(V 2) - T]

def evenPairingGraphCoefficient (b : Base K) : Fin 20 → K :=
  evenPairingCoefficient b.A b.T (E b 0) (Eprime b 0) (E b 1) (Eprime b 1)

local macro "prove_graph_coefficient " b:ident " using " u:ident : tactic =>
  `(tactic| (
    have hA := ($u).A
    have hT := ($u).T
    have hA1 := ($u).A1
    have hk := ($u).k
    have hz := ($u).z
    have hz1 := ($u).z1
    have hz2 := ($u).z2
    have hw := ($u).w
    have hwz := ($u).wz
    have hG := ($u).G
    simp [evenPairingGraphCoefficient,evenPairingCoefficient,E,Eprime,Eraw,
      pair,reflectScale,columnSign,k,f,W,L]
    all_goals field_simp [hA,hT,hA1,hk,hz,hz1,hz2,hw,hwz,hG]
    all_goals simp -failIfUnchanged only [G,G0,k]
    all_goals ring))

private theorem evenPairingGraphCoefficient_0 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 0=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_1 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 1=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_2 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 2=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_3 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 3=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_4 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 4=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_5 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 5=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_6 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 6=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_7 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 7=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_8 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 8=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_9 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 9=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_10 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 10=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_11 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 11=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_12 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 12=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_13 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 13=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_14 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 14=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_15 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 15=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_16 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 16=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_17 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 17=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_18 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 18=0 := by
  prove_graph_coefficient b using u

private theorem evenPairingGraphCoefficient_19 (b : Base K) (u : UnitOpen b) :
    evenPairingGraphCoefficient b 19=0 := by
  prove_graph_coefficient b using u

/-- Every graph coefficient vanishes as an exact rational identity. -/
theorem evenPairingGraphCoefficient_zero (b : Base K) (u : UnitOpen b) (i : Fin 20) :
    evenPairingGraphCoefficient b i=0 := by
  fin_cases i
  · exact evenPairingGraphCoefficient_0 b u
  · exact evenPairingGraphCoefficient_1 b u
  · exact evenPairingGraphCoefficient_2 b u
  · exact evenPairingGraphCoefficient_3 b u
  · exact evenPairingGraphCoefficient_4 b u
  · exact evenPairingGraphCoefficient_5 b u
  · exact evenPairingGraphCoefficient_6 b u
  · exact evenPairingGraphCoefficient_7 b u
  · exact evenPairingGraphCoefficient_8 b u
  · exact evenPairingGraphCoefficient_9 b u
  · exact evenPairingGraphCoefficient_10 b u
  · exact evenPairingGraphCoefficient_11 b u
  · exact evenPairingGraphCoefficient_12 b u
  · exact evenPairingGraphCoefficient_13 b u
  · exact evenPairingGraphCoefficient_14 b u
  · exact evenPairingGraphCoefficient_15 b u
  · exact evenPairingGraphCoefficient_16 b u
  · exact evenPairingGraphCoefficient_17 b u
  · exact evenPairingGraphCoefficient_18 b u
  · exact evenPairingGraphCoefficient_19 b u

end Brent.Paper2.Nonlinear.PhysicalSource
