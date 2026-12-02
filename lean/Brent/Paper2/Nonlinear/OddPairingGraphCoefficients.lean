import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! Exact graph coefficient certificates for both odd alternating
source pairings. Only A,T,z,w occur; the source mixing factors have
already been separated as polynomial coefficients. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def oddPairingCoefficient2 (A T : K) (X Y U V : Fin 4 → K) : Fin 20 → K :=
  ![-4*A^2*T^2*(V 1) + 4*A^2*T*(U 0) - 4*A^2*T*(V 1) + 4*A^2*T*(Y 1) + A^2*T + A^2 + 4*A*T^3*(U
    0) + A*T^3 + 4*A*T^2*(U 0) - 4*A*T^2*(V 1) + 4*A*T^2*(X 0) + 4*A*T^2*(Y 1) + 2*A*T^2 -
    4*A*T*(V 1) + 4*A*T*(X 0) + 4*A*T*(Y 1) + A*T + 4*T^4*(U 0) + 4*T^4*(X 0) + T^4 + 4*T^3*(X
    0) + T^3 + 4*T^2*(Y 1),
    16*A^2*(U 0)*(V 2) + 4*A^2*(U 0) + 4*A^2*(V 2) + A^2 + 4*A*T*(U 0) + 4*A*T*(X 0) + A*T +
    16*A*(U 0)*(V 2) + 4*A*(V 2) + 16*A*(X 0)*(Y 2) + 4*A*(X 0) + 16*(X 0)*(Y 2),
    -16*A^2*T^2*(U 0)*(V 2) + 4*A^2*T*(U 0) - 4*A^2*T*(V 2) + A^2 - 16*A*T^2*(U 0)*(V 2) +
    4*A*T^2*(U 0) + 16*A*T^2*(X 0)*(Y 2) + 4*A*T^2*(X 0) - 4*A*T*(V 2) + 4*A*T*(X 0) + A*T +
    16*T^2*(X 0)*(Y 2),
    16*A^2*T*(U 0)*(V 3) + 4*A^2*T*(U 0) + A^2*T + 4*A^2*(Y 3) + A^2 + 16*A*T^3*(U 0)*(V 3) +
    4*A*T^2*(U 0) + 4*A*T^2*(X 0) + 4*A*T^2*(Y 3) + 16*A*T*(X 0)*(Y 3) + 4*A*T*(X 0) + 16*T^3*(X
    0)*(Y 3),
    -16*A^2*(U 0)*(V 3) - 16*A*T^2*(U 0)*(V 3) - 4*A*T*(U 0) + 16*A*(X 0)*(Y 3) + 4*A*(Y 3) -
    4*T^2*(U 0) + 16*T^2*(X 0)*(Y 3) - 4*T^2*(X 0) + 4*T^2*(Y 3) - T^2 - 4*T*(X 0) - T,
    4*A^2*T^2*(U 1) - 4*A^2*T*(U 1) + 4*A^2*T*(V 0) + 4*A^2*T*(X 1) + A^2*T - A^2 + 4*A*T^3*(V
    0) + A*T^3 + 4*A*T^2*(U 1) - 4*A*T^2*(V 0) - 4*A*T^2*(X 1) - 4*A*T^2*(Y 0) - 2*A*T^2 -
    4*A*T*(U 1) + 4*A*T*(X 1) + 4*A*T*(Y 0) + A*T - 4*T^4*(V 0) - 4*T^4*(Y 0) - T^4 + 4*T^3*(Y
    0) + T^3 - 4*T^2*(X 1),
    16*A^3*(U 1)*(V 2) + 4*A^2*T*(U 1) + 32*A^2*(U 1)*(V 2) - 4*A^2*(U 1) - 4*A^2*(V 2) +
    16*A^2*(X 1)*(Y 2) + 4*A^2*(X 1) - 4*A*T^2*(V 2) + 4*A*T*(U 1) - 4*A*T*(X 1) - A*T + 16*A*(U
    1)*(V 2) - 4*A*(U 1) - 4*A*(V 2) + 32*A*(X 1)*(Y 2) + 4*A*(X 1) + A - T^3 - 4*T^2*(V 2) +
    T^2 - 4*T*(X 1) + 16*(X 1)*(Y 2),
    -16*A^3*T^2*(U 1)*(V 2) - 4*A^3*T^2*(U 1) + 4*A^3*T*(U 1) - 4*A^3*T*(V 2) - 4*A^3*T*(X 1) -
    A^3*T + A^3 - 4*A^2*T^3*(V 2) - A^2*T^3 - 32*A^2*T^2*(U 1)*(V 2) - 4*A^2*T^2*(U 1) +
    16*A^2*T^2*(X 1)*(Y 2) + 4*A^2*T^2*(X 1) + A^2*T^2 + 4*A^2*T*(U 1) - 4*A^2*T*(V 2) -
    4*A^2*T*(X 1) - 4*A*T^3*(V 2) - 16*A*T^2*(U 1)*(V 2) + 32*A*T^2*(X 1)*(Y 2) + 4*A*T^2*(X 1)
    + 16*T^2*(X 1)*(Y 2),
    16*A^3*T*(U 1)*(V 3) + 16*A^2*T^3*(U 1)*(V 3) + 4*A^2*T^2*(U 1) + 16*A^2*T*(U 1)*(V 3) -
    4*A^2*T*(U 1) + 16*A^2*T*(X 1)*(Y 3) + 4*A^2*T*(X 1) - 4*A^2*(Y 3) - A^2 + 16*A*T^3*(U 1)*(V
    3) + 16*A*T^3*(X 1)*(Y 3) + 4*A*T^2*(U 1) - 4*A*T^2*(X 1) - 8*A*T^2*(Y 3) - A*T^2 - 4*A*T*(U
    1) + 16*A*T*(X 1)*(Y 3) + 4*A*T*(X 1) + A*T - 4*T^4*(Y 3) + 16*T^3*(X 1)*(Y 3) + T^3 -
    4*T^2*(X 1),
    -16*A^3*(U 1)*(V 3) - 16*A^2*T^2*(U 1)*(V 3) + 4*A^2*T^2*(U 1) - 4*A^2*T*(U 1) + 4*A^2*T*(X
    1) + A^2*T - 16*A^2*(U 1)*(V 3) + 16*A^2*(X 1)*(Y 3) + 4*A^2*(Y 3) + A*T^3 - 16*A*T^2*(U
    1)*(V 3) + 4*A*T^2*(U 1) + 16*A*T^2*(X 1)*(Y 3) - 4*A*T^2*(X 1) + 8*A*T^2*(Y 3) - A*T^2 -
    4*A*T*(U 1) + 4*A*T*(X 1) + 16*A*(X 1)*(Y 3) + 4*T^4*(Y 3) - T^4 + 16*T^2*(X 1)*(Y 3) -
    4*T^2*(X 1),
    16*A^2*(U 2)*(V 0) + 4*A^2*(U 2) - 4*A^2*(V 0) - A^2 + 4*A*T*(V 0) + 4*A*T*(Y 0) + A*T +
    16*A*(U 2)*(V 0) + 4*A*(U 2) + 16*A*(X 2)*(Y 0) - 4*A*(Y 0) + 16*(X 2)*(Y 0),
    -16*A^2*T^2*(U 2)*(V 0) + 4*A^2*T*(U 2) + 4*A^2*T*(V 0) - A^2 - 16*A*T^2*(U 2)*(V 0) -
    4*A*T^2*(V 0) + 16*A*T^2*(X 2)*(Y 0) - 4*A*T^2*(Y 0) + 4*A*T*(U 2) + 4*A*T*(Y 0) + A*T +
    16*T^2*(X 2)*(Y 0),
    16*A^3*(U 2)*(V 1) + 4*A^2*T*(V 1) + 32*A^2*(U 2)*(V 1) - 4*A^2*(U 2) + 4*A^2*(V 1) +
    16*A^2*(X 2)*(Y 1) - 4*A^2*(Y 1) - 4*A*T^2*(U 2) + 4*A*T*(V 1) - 4*A*T*(Y 1) - A*T + 16*A*(U
    2)*(V 1) - 4*A*(U 2) + 4*A*(V 1) + 32*A*(X 2)*(Y 1) - 4*A*(Y 1) - A - T^3 - 4*T^2*(U 2) -
    T^2 - 4*T*(Y 1) + 16*(X 2)*(Y 1),
    -16*A^3*T^2*(U 2)*(V 1) + 4*A^3*T^2*(V 1) + 4*A^3*T*(U 2) + 4*A^3*T*(V 1) - 4*A^3*T*(Y 1) -
    A^3*T - A^3 + 4*A^2*T^3*(U 2) - A^2*T^3 - 32*A^2*T^2*(U 2)*(V 1) + 4*A^2*T^2*(V 1) +
    16*A^2*T^2*(X 2)*(Y 1) - 4*A^2*T^2*(Y 1) - A^2*T^2 + 4*A^2*T*(U 2) + 4*A^2*T*(V 1) -
    4*A^2*T*(Y 1) + 4*A*T^3*(U 2) - 16*A*T^2*(U 2)*(V 1) + 32*A*T^2*(X 2)*(Y 1) - 4*A*T^2*(Y 1)
    + 16*T^2*(X 2)*(Y 1),
    -4*A*T*(U 2) + A*T + 4*A*(Y 3) + A + 4*T^2*(Y 3) - T^2 - 4*T*(U 2) - T,
    16*A^2*T*(U 3)*(V 0) - 4*A^2*T*(V 0) - A^2*T - 4*A^2*(X 3) + A^2 + 16*A*T^3*(U 3)*(V 0) +
    4*A*T^2*(V 0) - 4*A*T^2*(X 3) + 4*A*T^2*(Y 0) + 16*A*T*(X 3)*(Y 0) - 4*A*T*(Y 0) + 16*T^3*(X
    3)*(Y 0),
    -16*A^2*(U 3)*(V 0) - 16*A*T^2*(U 3)*(V 0) - 4*A*T*(V 0) + 16*A*(X 3)*(Y 0) + 4*A*(X 3) +
    4*T^2*(V 0) + 16*T^2*(X 3)*(Y 0) + 4*T^2*(X 3) + 4*T^2*(Y 0) + T^2 - 4*T*(Y 0) - T,
    16*A^3*T*(U 3)*(V 1) + 16*A^2*T^3*(U 3)*(V 1) + 4*A^2*T^2*(V 1) + 16*A^2*T*(U 3)*(V 1) +
    4*A^2*T*(V 1) + 16*A^2*T*(X 3)*(Y 1) - 4*A^2*T*(Y 1) + 4*A^2*(X 3) - A^2 + 16*A*T^3*(U 3)*(V
    1) + 16*A*T^3*(X 3)*(Y 1) + 4*A*T^2*(V 1) + 8*A*T^2*(X 3) - 4*A*T^2*(Y 1) - A*T^2 + 4*A*T*(V
    1) + 16*A*T*(X 3)*(Y 1) - 4*A*T*(Y 1) - A*T + 4*T^4*(X 3) + 16*T^3*(X 3)*(Y 1) - T^3 -
    4*T^2*(Y 1),
    -16*A^3*(U 3)*(V 1) - 16*A^2*T^2*(U 3)*(V 1) - 4*A^2*T^2*(V 1) - 4*A^2*T*(V 1) + 4*A^2*T*(Y
    1) + A^2*T - 16*A^2*(U 3)*(V 1) + 16*A^2*(X 3)*(Y 1) + 4*A^2*(X 3) + A*T^3 - 16*A*T^2*(U
    3)*(V 1) - 4*A*T^2*(V 1) + 16*A*T^2*(X 3)*(Y 1) + 8*A*T^2*(X 3) + 4*A*T^2*(Y 1) + A*T^2 -
    4*A*T*(V 1) + 4*A*T*(Y 1) + 16*A*(X 3)*(Y 1) + 4*T^4*(X 3) + T^4 + 16*T^2*(X 3)*(Y 1) +
    4*T^2*(Y 1),
    4*A*T*(V 2) + A*T + 4*A*(X 3) - A + 4*T^2*(X 3) + T^2 + 4*T*(V 2) - T]

def oddPairingGraphCoefficient2 (b : Base K) : Fin 20 → K :=
  oddPairingCoefficient2 b.A b.T (E b 2) (Eprime b 0) (E b 1) (Eprime b 3)

def oddPairingCoefficient3 (A T : K) (X Y U V : Fin 4 → K) : Fin 19 → K :=
  ![-A*T*(U 0) + A*T*(V 1) + A*T*(X 0) - A*T*(Y 1) + A*(U 0) + A*(V 1) + A*(X 0) + A*(Y 1) -
    T^3*(U 0) + T^3*(X 0) + T^2*(U 0) + T^2*(X 0) + T*(V 1) - T*(Y 1) + (V 1) + (Y 1),
    -2*A*T*(U 0) + 2*A*T*(X 0) - 8*A*(U 0)*(V 2) + 2*A*(U 0) - 2*A*(V 2) + 8*A*(X 0)*(Y 2) +
    2*A*(X 0) + 2*A*(Y 2) + A - 8*(U 0)*(V 2) - 2*(V 2) + 8*(X 0)*(Y 2) + 2*(Y 2),
    8*A*T*(U 0)*(V 2) - 2*A*T*(U 0) + 8*A*T*(X 0)*(Y 2) + 2*A*T*(X 0) + 2*A*(U 0) + 2*A*(V 2) +
    2*A*(X 0) - 2*A*(Y 2) - A + 8*T*(U 0)*(V 2) + 8*T*(X 0)*(Y 2) + 2*(V 2) - 2*(Y 2),
    -A*T*(U 0) + A*T*(X 0) - 4*A*(U 0)*(V 3) + A*(U 0) + 4*A*(X 0)*(Y 3) + A*(X 0) - 4*T^2*(U
    0)*(V 3) + 4*T^2*(X 0)*(Y 3),
    4*A*(U 0)*(V 3) + 4*A*(X 0)*(Y 3) + 4*T^2*(U 0)*(V 3) + T^2*(U 0) + 4*T^2*(X 0)*(Y 3) -
    T^2*(X 0) - T*(U 0) - T*(X 0),
    A^3*(U 1) + A^3*(X 1) + A^2*T*(U 1) - A^2*T*(X 1) + A^2*(U 1) - A^2*(V 0) + A^2*(X 1) -
    A^2*(Y 0) - A*T^2*(V 0) - A*T^2*(Y 0) + A*T*(U 1) + A*T*(V 0) - A*T*(X 1) - A*T*(Y 0) +
    T^3*(V 0) - T^3*(Y 0),
    -8*A^3*(U 1)*(V 2) + 2*A^3*(U 1) + 8*A^3*(X 1)*(Y 2) + 2*A^3*(X 1) + 2*A^2*T*(U 1) -
    2*A^2*T*(X 1) - 16*A^2*(U 1)*(V 2) + 2*A^2*(U 1) + 2*A^2*(V 2) + 16*A^2*(X 1)*(Y 2) +
    2*A^2*(X 1) - 2*A^2*(Y 2) - A^2 + 2*A*T^2*(V 2) - 2*A*T^2*(Y 2) - A*T^2 + 2*A*T*(U 1) -
    2*A*T*(X 1) - 8*A*(U 1)*(V 2) + 2*A*(V 2) + 8*A*(X 1)*(Y 2) - 2*A*(Y 2) + 2*T^2*(V 2) -
    2*T^2*(Y 2),
    -2*A^3*(U 1) - 2*A^3*(X 1) + 8*A^2*T*(U 1)*(V 2) - 2*A^2*T*(U 1) + 8*A^2*T*(X 1)*(Y 2) +
    2*A^2*T*(X 1) - 2*A^2*(U 1) + 2*A^2*(V 2) - 2*A^2*(X 1) - 2*A^2*(Y 2) - A^2 + 2*A*T^2*(V 2)
    - 2*A*T^2*(Y 2) - A*T^2 + 16*A*T*(U 1)*(V 2) - 2*A*T*(U 1) + 16*A*T*(X 1)*(Y 2) + 2*A*T*(X
    1) + 2*A*(V 2) - 2*A*(Y 2) + 2*T^2*(V 2) - 2*T^2*(Y 2) + 8*T*(U 1)*(V 2) + 8*T*(X 1)*(Y 2),
    -4*A*(U 1)*(V 3) + A*(U 1) + 4*A*(X 1)*(Y 3) + A*(X 1) - 4*T^2*(U 1)*(V 3) + 4*T^2*(X 1)*(Y
    3) + T*(U 1) - T*(X 1),
    A*T*(U 1) + A*T*(X 1) + 4*A*(U 1)*(V 3) + 4*A*(X 1)*(Y 3) + 4*T^2*(U 1)*(V 3) + T^2*(U 1) +
    4*T^2*(X 1)*(Y 3) - T^2*(X 1),
    -4*A*(U 2)*(V 0) + A*(V 0) + 4*A*(X 2)*(Y 0) + A*(Y 0) - T*(V 0) + T*(Y 0) - 4*(U 2)*(V 0) +
    4*(X 2)*(Y 0),
    4*A*T*(U 2)*(V 0) + 4*A*T*(X 2)*(Y 0) - A*(V 0) - A*(Y 0) + 4*T*(U 2)*(V 0) + T*(V 0) +
    4*T*(X 2)*(Y 0) - T*(Y 0),
    -4*A*(U 2)*(V 1) + 4*A*(X 2)*(Y 1) - T*(V 1) + T*(Y 1) - 4*(U 2)*(V 1) - (V 1) + 4*(X 2)*(Y
    1) - (Y 1),
    4*A*T*(U 2)*(V 1) - A*T*(V 1) + 4*A*T*(X 2)*(Y 1) + A*T*(Y 1) - A*(V 1) - A*(Y 1) + 4*T*(U
    2)*(V 1) + 4*T*(X 2)*(Y 1),
    -2*A^2*(U 3) - 2*A^2*(X 3) - 2*A*T^2*(U 3) - 2*A*T^2*(X 3) - 8*A*T*(U 3)*(V 0) + 2*A*T*(V 0)
    + 8*A*T*(X 3)*(Y 0) + 2*A*T*(Y 0) - A*T - 8*T^3*(U 3)*(V 0) + 8*T^3*(X 3)*(Y 0) - 2*T^2*(V
    0) + 2*T^2*(Y 0),
    8*A^2*(U 3)*(V 0) + 2*A^2*(U 3) + 8*A^2*(X 3)*(Y 0) + 2*A^2*(X 3) + 8*A*T^2*(U 3)*(V 0) +
    2*A*T^2*(U 3) + 8*A*T^2*(X 3)*(Y 0) + 2*A*T^2*(X 3) + 2*A*T*(V 0) + 2*A*T*(Y 0) + A*T -
    2*T^2*(V 0) + 2*T^2*(Y 0),
    -8*A^2*T*(U 3)*(V 1) + 8*A^2*T*(X 3)*(Y 1) + 2*A^2*(U 3) + 2*A^2*(X 3) - 8*A*T^3*(U 3)*(V 1)
    + 8*A*T^3*(X 3)*(Y 1) + 4*A*T^2*(U 3) - 2*A*T^2*(V 1) + 4*A*T^2*(X 3) + 2*A*T^2*(Y 1) -
    8*A*T*(U 3)*(V 1) - 2*A*T*(V 1) + 8*A*T*(X 3)*(Y 1) - 2*A*T*(Y 1) + A*T + 2*T^4*(U 3) +
    2*T^4*(X 3) - 8*T^3*(U 3)*(V 1) + 8*T^3*(X 3)*(Y 1) + T^3 - 2*T^2*(V 1) + 2*T^2*(Y 1) -
    2*T*(V 1) - 2*T*(Y 1),
    8*A^2*(U 3)*(V 1) + 2*A^2*(U 3) + 8*A^2*(X 3)*(Y 1) + 2*A^2*(X 3) + 8*A*T^2*(U 3)*(V 1) +
    4*A*T^2*(U 3) + 2*A*T^2*(V 1) + 8*A*T^2*(X 3)*(Y 1) + 4*A*T^2*(X 3) - 2*A*T^2*(Y 1) +
    2*A*T*(V 1) + 2*A*T*(Y 1) + A*T + 8*A*(U 3)*(V 1) + 8*A*(X 3)*(Y 1) + 2*T^4*(U 3) + 2*T^4*(X
    3) + T^3 + 8*T^2*(U 3)*(V 1) + 2*T^2*(V 1) + 8*T^2*(X 3)*(Y 1) - 2*T^2*(Y 1) + 2*T*(V 1) +
    2*T*(Y 1),
    A^2*(U 3) + A^2*(X 3) + A*T^2*(U 3) + A*T^2*(X 3) - A*T*(V 2) + A*T*(Y 2) + A*T - T*(V 2) +
    T*(Y 2)]

def oddPairingGraphCoefficient3 (b : Base K) : Fin 19 → K :=
  oddPairingCoefficient3 b.A b.T (E b 3) (Eprime b 0) (E b 1) (Eprime b 2)

local macro "prove_odd_graph_coefficient " b:ident " using " u:ident : tactic =>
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
    dsimp only [oddPairingGraphCoefficient2,oddPairingCoefficient2,
      oddPairingGraphCoefficient3,oddPairingCoefficient3]
    simp [E,Eprime,Eraw,
      pair,reflectScale,columnSign,k,f,W,L]
    all_goals field_simp [hA,hT,hA1,hk,hz,hz1,hz2,hw,hwz,hG]
    all_goals simp -failIfUnchanged only [G,G0,k,or_true]
    all_goals ring
    all_goals simp -failIfUnchanged only [or_true]))

private theorem oddPairingGraphCoefficient2_0 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 0=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_1 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 1=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_2 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 2=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_3 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 3=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_4 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 4=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_5 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 5=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_6 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 6=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_7 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 7=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_8 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 8=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_9 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 9=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_10 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 10=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_11 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 11=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_12 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 12=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_13 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 13=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_14 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 14=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_15 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 15=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_16 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 16=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_17 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 17=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_18 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 18=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient2_19 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient2 b 19=0 := by
  prove_odd_graph_coefficient b using u

theorem oddPairingGraphCoefficient2_zero (b : Base K) (u : UnitOpen b) (i : Fin 20) :
    oddPairingGraphCoefficient2 b i=0 := by
  fin_cases i
  · exact oddPairingGraphCoefficient2_0 b u
  · exact oddPairingGraphCoefficient2_1 b u
  · exact oddPairingGraphCoefficient2_2 b u
  · exact oddPairingGraphCoefficient2_3 b u
  · exact oddPairingGraphCoefficient2_4 b u
  · exact oddPairingGraphCoefficient2_5 b u
  · exact oddPairingGraphCoefficient2_6 b u
  · exact oddPairingGraphCoefficient2_7 b u
  · exact oddPairingGraphCoefficient2_8 b u
  · exact oddPairingGraphCoefficient2_9 b u
  · exact oddPairingGraphCoefficient2_10 b u
  · exact oddPairingGraphCoefficient2_11 b u
  · exact oddPairingGraphCoefficient2_12 b u
  · exact oddPairingGraphCoefficient2_13 b u
  · exact oddPairingGraphCoefficient2_14 b u
  · exact oddPairingGraphCoefficient2_15 b u
  · exact oddPairingGraphCoefficient2_16 b u
  · exact oddPairingGraphCoefficient2_17 b u
  · exact oddPairingGraphCoefficient2_18 b u
  · exact oddPairingGraphCoefficient2_19 b u

private theorem oddPairingGraphCoefficient3_0 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 0=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_1 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 1=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_2 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 2=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_3 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 3=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_4 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 4=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_5 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 5=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_6 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 6=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_7 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 7=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_8 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 8=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_9 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 9=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_10 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 10=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_11 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 11=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_12 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 12=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_13 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 13=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_14 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 14=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_15 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 15=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_16 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 16=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_17 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 17=0 := by
  prove_odd_graph_coefficient b using u

private theorem oddPairingGraphCoefficient3_18 (b : Base K) (u : UnitOpen b) :
    oddPairingGraphCoefficient3 b 18=0 := by
  prove_odd_graph_coefficient b using u

theorem oddPairingGraphCoefficient3_zero (b : Base K) (u : UnitOpen b) (i : Fin 19) :
    oddPairingGraphCoefficient3 b i=0 := by
  fin_cases i
  · exact oddPairingGraphCoefficient3_0 b u
  · exact oddPairingGraphCoefficient3_1 b u
  · exact oddPairingGraphCoefficient3_2 b u
  · exact oddPairingGraphCoefficient3_3 b u
  · exact oddPairingGraphCoefficient3_4 b u
  · exact oddPairingGraphCoefficient3_5 b u
  · exact oddPairingGraphCoefficient3_6 b u
  · exact oddPairingGraphCoefficient3_7 b u
  · exact oddPairingGraphCoefficient3_8 b u
  · exact oddPairingGraphCoefficient3_9 b u
  · exact oddPairingGraphCoefficient3_10 b u
  · exact oddPairingGraphCoefficient3_11 b u
  · exact oddPairingGraphCoefficient3_12 b u
  · exact oddPairingGraphCoefficient3_13 b u
  · exact oddPairingGraphCoefficient3_14 b u
  · exact oddPairingGraphCoefficient3_15 b u
  · exact oddPairingGraphCoefficient3_16 b u
  · exact oddPairingGraphCoefficient3_17 b u
  · exact oddPairingGraphCoefficient3_18 b u

end Brent.Paper2.Nonlinear.PhysicalSource
