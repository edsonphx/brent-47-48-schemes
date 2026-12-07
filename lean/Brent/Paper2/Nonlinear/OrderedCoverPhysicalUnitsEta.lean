import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsCubic
import Brent.Paper2.Residual.RelativeMovingRegular
import Brent.Paper2.Nonlinear.MarkedEtaRegularity

/-! Exact regularity of the encoded eta denominator polynomials. These
proofs evaluate the original integer polynomials through a common
coefficient ring. They do not reduce an arbitrary rational function
modulo the witness prime. -/
namespace Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
open ModularRegularAt
open RankSource
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open RankPhysical

theorem eta_f9_regular (o : Fin 2) :
    At (ctx o)
      (Receiving.EtaArchive.eval ![base.A,base.T,base.z,base.physical.w]
        Receiving.EtaArchive.f9)
      (Receiving.EtaArchive.eval ![anchor.A,anchor.T,anchor.z,anchor.physical.w]
        Receiving.EtaArchive.f9) := by
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact A_regular o
  · exact T_regular o
  · exact z_regular o
  · exact w_regular o

theorem eta_den_regular (o : Fin 2) :
    At (ctx o)
      (Receiving.EtaArchive.denominator base.A base.T base.s base.r base.z base.physical.w)
      (Receiving.EtaArchive.denominator anchor.A anchor.T anchor.s anchor.r anchor.z
        anchor.physical.w) := by
  unfold Receiving.EtaArchive.denominator
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact s_regular o
  · exact r_regular o
  · exact A_regular o
  · exact T_regular o
  · exact z_regular o
  · exact w_regular o

theorem eta_f9_mark :
    Receiving.EtaArchive.eval ![anchor.A,anchor.T,anchor.z,anchor.physical.w]
      Receiving.EtaArchive.f9 = (692 : E) := by decide +kernel

theorem eta_den_mark :
    Receiving.EtaArchive.denominator anchor.A anchor.T anchor.s anchor.r anchor.z
      anchor.physical.w = (783 : E) := by decide +kernel

theorem eta_f9_nonzero :
    Receiving.EtaArchive.eval ![base.A,base.T,base.z,base.physical.w]
      Receiving.EtaArchive.f9 ≠ 0 :=
  generic_ne (eta_f9_regular 0) (by rw [eta_f9_mark]; decide)

theorem eta_den_nonzero :
    Receiving.EtaArchive.denominator base.A base.T base.s base.r base.z
      base.physical.w ≠ 0 :=
  generic_ne (eta_den_regular 0) (by rw [eta_den_mark]; decide)

theorem eta_slot_den_nonzero :
    (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 8) *
      (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 9) ≠ 0 := by
  change (base.z+1) *
    Receiving.EtaArchive.eval ![base.A,base.T,base.z,base.physical.w]
      Receiving.EtaArchive.f9 ≠ 0
  exact mul_ne_zero (physical_open 0).z1 eta_f9_nonzero

theorem eta_slot_den_with_A_nonzero :
    ((Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 8) *
      (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 9)) *
      (Receiving.EtaArchive.factors base.A base.T base.z base.physical.w 11) ≠ 0 :=
  mul_ne_zero eta_slot_den_nonzero (physical_open 0).A

end
end Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
