import Brent.Paper2.Nonlinear.EtaArchive
import Mathlib.Tactic.NormNum

/-! Exact denominator certificates at the original rational receiving
anchor. The archived polynomial is bound to its existing physical
factorization before the closed rational calculation. -/
namespace Brent.Paper2.Nonlinear.Receiving.EtaArchive
open PhysicalSource

theorem anchor_slot_factor_nine :
    factors anchorBase.A anchorBase.T anchorBase.z anchorBase.physical.w 9 =
      (12238706421 / 16 : Rat) := by
  change eval
    (![anchorBase.physical.A,anchorBase.physical.T,anchorBase.physical.z,
      anchorBase.physical.w] : Fin 4 → Rat) f9 = _
  rw [EtaDivisionData.f9_binding anchorBase.physical,
    EtaDivisionData.f9_factor anchorBase.physical]
  norm_num [GraphReflection.lvN,GraphReflection.F,GraphReflection.hn,
    GraphReflection.dn,GraphReflection.BN,Receiving.tr,Receiving.det,
    PhysicalSource.L,GraphBase.physical,OriginalTotal.physicalBase,anchorBase]

theorem anchor_slot_denominator_nonzero :
    (factors anchorBase.A anchorBase.T anchorBase.z anchorBase.physical.w 8) *
      (factors anchorBase.A anchorBase.T anchorBase.z anchorBase.physical.w 9) ≠ 0 := by
  change (anchorBase.z+1) *
    factors anchorBase.A anchorBase.T anchorBase.z anchorBase.physical.w 9 ≠ 0
  rw [anchor_slot_factor_nine]
  norm_num [anchorBase]

theorem anchor_slot_denominator_with_A_nonzero :
    ((factors anchorBase.A anchorBase.T anchorBase.z anchorBase.physical.w 8) *
      (factors anchorBase.A anchorBase.T anchorBase.z anchorBase.physical.w 9)) *
        (factors anchorBase.A anchorBase.T anchorBase.z anchorBase.physical.w 11) ≠ 0 := by
  apply mul_ne_zero anchor_slot_denominator_nonzero
  change anchorBase.A ≠ 0
  norm_num [anchorBase]

theorem anchor_eta_denominator :
    denominator anchorBase.A anchorBase.T anchorBase.s anchorBase.r
      anchorBase.z anchorBase.physical.w = anchorDen := by
  have hw : anchorBase.physical.w = (117/32 : Rat) := by
    norm_num [GraphBase.physical,OriginalTotal.physicalBase,anchorBase]
  rw [hw]
  exact denominator_at_anchor

theorem anchor_eta_denominator_nonzero :
    denominator anchorBase.A anchorBase.T anchorBase.s anchorBase.r
      anchorBase.z anchorBase.physical.w ≠ 0 := by
  rw [anchor_eta_denominator]
  norm_num [anchorDen]

end Brent.Paper2.Nonlinear.Receiving.EtaArchive
