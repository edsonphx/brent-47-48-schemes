import Brent.Paper2.Nonlinear.ReceivingAnchorData
import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact two-dimensional certificates for the original receiving gauge.
All matrices below are the original graph/gauge expressions at anchorBase.
The determinant checks use the two-by-two formula, so no permutation
enumeration or generic determinant reduction is needed. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem anchor_physical_units : UnitOpen anchorBase.physical := by
  constructor <;>
    norm_num [anchorBase,GraphBase.physical,OriginalTotal.physicalBase,G,G0,k]

theorem anchor_graph_matrix :
    graphY anchorBase.A anchorBase.T anchorBase.z anchorBase.y anchorBase.c =
      !![-8619/7120,-2457/160;45/1424,35/32] := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_graph_determinant :
    (graphY anchorBase.A anchorBase.T anchorBase.z anchorBase.y anchorBase.c).det =
      -9555/11392 := by
  rw [anchor_graph_matrix,Matrix.det_fin_two]
  norm_num

theorem anchor_graph_nonzero :
    (graphY anchorBase.A anchorBase.T anchorBase.z anchorBase.y anchorBase.c).det ≠ 0 := by
  rw [anchor_graph_determinant]
  norm_num

theorem anchor_odd_graph_determinant :
    (Matrix.of (fun i j =>
      graphY anchorBase.A anchorBase.T anchorBase.z anchorBase.y anchorBase.c i j *
        MarkedGraph.had anchorBase.A anchorBase.T i j)).det = -238875/11392 := by
  rw [Matrix.det_fin_two,anchor_graph_matrix]
  norm_num [Matrix.of_apply,MarkedGraph.had,anchorBase]

theorem anchor_odd_graph_nonzero :
    (Matrix.of (fun i j =>
      graphY anchorBase.A anchorBase.T anchorBase.z anchorBase.y anchorBase.c i j *
        MarkedGraph.had anchorBase.A anchorBase.T i j)).det ≠ 0 := by
  rw [anchor_odd_graph_determinant]
  norm_num

theorem anchor_gauge_B : (gauge anchorBase).B = !![5/52,-9/4;-3/4,-1093/100] := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_gauge_h : (gauge anchorBase).h = -3521/325 := by
  change tr (gauge anchorBase).B = _
  rw [anchor_gauge_B]
  norm_num [tr]

theorem anchor_gauge_d : (gauge anchorBase).d = -178/65 := by
  change det (gauge anchorBase).B = _
  rw [anchor_gauge_B]
  norm_num [det]

theorem anchor_gauge_denominator :
    4*(gauge anchorBase).d*(anchorBase.z+1)^2-
      (gauge anchorBase).h*(gauge anchorBase).h*anchorBase.z*(anchorBase.z+2) =
        -326463584/105625 := by
  rw [anchor_gauge_h,anchor_gauge_d]
  norm_num [anchorBase]

theorem anchor_gauge_denominator_nonzero :
    4*(gauge anchorBase).d*(anchorBase.z+1)^2-
      (gauge anchorBase).h*(gauge anchorBase).h*anchorBase.z*(anchorBase.z+2) ≠ 0 := by
  rw [anchor_gauge_denominator]
  norm_num

theorem anchor_gauge_av : (gauge anchorBase).av = -723125/20403974 := by
  change -2*(gauge anchorBase).d*(anchorBase.z+1)*(anchorBase.z+2)/
    (4*(gauge anchorBase).d*(anchorBase.z+1)^2-
      (gauge anchorBase).h*(gauge anchorBase).h*anchorBase.z*(anchorBase.z+2)) = _
  rw [anchor_gauge_denominator,anchor_gauge_d]
  norm_num [anchorBase]

theorem anchor_gauge_bv : (gauge anchorBase).bv = 3432975/40807948 := by
  change (gauge anchorBase).h*anchorBase.z*(anchorBase.z+2)/
    (4*(gauge anchorBase).d*(anchorBase.z+1)^2-
      (gauge anchorBase).h*(gauge anchorBase).h*anchorBase.z*(anchorBase.z+2)) = _
  rw [anchor_gauge_denominator,anchor_gauge_h]
  norm_num [anchorBase]

theorem anchor_gauge_lv : (gauge anchorBase).lv = -16788349/102019870 := by
  change 1+2*(gauge anchorBase).av+
    anchorBase.z*(gauge anchorBase).h*(gauge anchorBase).bv/(anchorBase.z+1) = _
  rw [anchor_gauge_h,anchor_gauge_av,anchor_gauge_bv]
  norm_num [anchorBase]

theorem anchor_gauge_lv_nonzero : (gauge anchorBase).lv ≠ 0 := by
  rw [anchor_gauge_lv]
  norm_num

theorem anchor_gauge_V : (gauge anchorBase).V =
    !![158767167/163231792,-30896775/163231792;
       -10298925/163231792,7357125/163231792] := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_gauge_Vo : (gauge anchorBase).Vo =
    !![19774599/16788349,-10298925/16788349;
       -3432975/16788349,-24050625/33576698] := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

theorem anchor_gauge_J : (gauge anchorBase).J = !![0,-3;1,0] := rfl

theorem anchor_even_frame_determinant :
    ((gauge anchorBase).V*(gauge anchorBase).J).det = 3904875/40807948 := by
  rw [anchor_gauge_V,anchor_gauge_J,Matrix.det_fin_two]
  norm_num [Matrix.mul_apply,Fin.sum_univ_two]

theorem anchor_even_frame_nonzero :
    ((gauge anchorBase).V*(gauge anchorBase).J).det ≠ 0 := by
  rw [anchor_even_frame_determinant]
  norm_num

theorem anchor_odd_frame_determinant :
    ((gauge anchorBase).Vo*(gauge anchorBase).J).det = -97621875/33576698 := by
  rw [anchor_gauge_Vo,anchor_gauge_J,Matrix.det_fin_two]
  norm_num [Matrix.mul_apply,Fin.sum_univ_two]

theorem anchor_odd_frame_nonzero :
    ((gauge anchorBase).Vo*(gauge anchorBase).J).det ≠ 0 := by
  rw [anchor_odd_frame_determinant]
  norm_num

theorem anchor_gauge_tg : (gauge anchorBase).tg =
    !![356424657/81615896,131424228367/2040397400;
       -220718305/3183019944,-356424657/81615896] := by
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

end Brent.Paper2.Nonlinear.Receiving
