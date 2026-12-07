import Brent.Paper2.Nonlinear.OddPairingGraphCoefficientData

/-! Exact graph coefficients for the original second odd pairing. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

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

end Brent.Paper2.Nonlinear.PhysicalSource
