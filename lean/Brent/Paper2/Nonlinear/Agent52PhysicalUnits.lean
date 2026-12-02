import Brent.Paper2.Nonlinear.Agent38ComplementBindingClearing
import Brent.Paper2.Nonlinear.Agent30OddRankMixing
import Brent.Paper2.Nonlinear.Agent31GraphRankPhysical
import Brent.Paper2.Nonlinear.Agent33MarkedDescentPencils
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsCubic

namespace Brent.Paper2.Nonlinear.Agent52PhysicalUnits

open Receiving PhysicalSource
open Agent27RankSource (base firstRoot secondRoot)
open Agent34PhysicalUnits (orderedInput)

noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq Agent27RankSource.K := Classical.decEq _
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem odd_eta_anchor_ne :
    EtaArchive.denominator Agent30OddRankSource.anchor.A
      Agent30OddRankSource.anchor.T Agent30OddRankSource.anchor.s
      Agent30OddRankSource.anchor.r Agent30OddRankSource.anchor.z
      Agent30OddRankSource.anchor.physical.w ≠ 0 := by
  decide

theorem generic_eta_den_nonzero :
    EtaDivisionData.etaDen base.physical ≠ 0 := by
  obtain ⟨r, he, hm⟩ := Agent30OddRankMixing.denominator_regular ()
  intro hz
  have hz' : Agent30OddRankSource.emb () r = 0 := by
    rw [he]
    change EtaArchive.denominator base.physical.A base.physical.T
      base.physical.s base.physical.r base.physical.z base.physical.w = 0
    rw [EtaDivisionData.etaDen_binding]
    exact hz
  have hr : r = 0 :=
    Agent30OddRankSource.emb_inj () (hz'.trans (map_zero _).symm)
  exact odd_eta_anchor_ne (by rw [← hm, hr, map_zero])

theorem etaDen_map {F G : Type*} [Field F] [Field G]
    [CharZero F] [CharZero G] [DecidableEq F] [DecidableEq G]
    (f : F →+* G) (b : PhysicalSource.Base F) :
    f (EtaDivisionData.etaDen b) =
      EtaDivisionData.etaDen (Agent31GraphRankPhysical.mapPhysical f b) := by
  rw [← EtaDivisionData.etaDen_binding, ← EtaDivisionData.etaDen_binding]
  exact Agent33MarkedDescentPencils.denominator_map f b.A b.T b.s b.r b.z b.w

local instance (o : Fin 2) :
    DecidableEq (Agent31GraphRankLocal.L o) := Classical.decEq _

theorem graph_eta_den_nonzero (o : Fin 2) :
    EtaDivisionData.etaDen (Agent31GraphRankPhysical.physicalBase o).physical ≠ 0 := by
  rw [Agent31GraphRankPhysical.physicalBase,
    Agent31GraphRankPhysical.physical_map, ← etaDen_map]
  intro hz
  exact generic_eta_den_nonzero
    ((Agent27RankGraph.baseFieldMap o).injective (hz.trans (map_zero _).symm))

theorem genericLrow_nonzero :
    (ActualDonorDivision.Lrow base 1).det ≠ 0 := by
  rw [ActualDonorDivision.Lrow, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (Agent34PhysicalUnits.receiver_reference 0)
    (Agent34PhysicalUnits.omega_nonzero 0)

theorem generic_clearedAxis_zero_iff (h : Fin 2) :
    Agent26CrossBoundary.clearedAxis base firstRoot secondRoot h = 0 ↔
      ActualCrossReduction.leftMatrix base (orderedInput 0 0)
        firstRoot secondRoot h 0 = 0 :=
  Agent35CrossComplement.clearedAxis_zero_iff
    (Agent34PhysicalUnits.actual_openChart 0 0) h
    (Agent34PhysicalUnits.receiver_reference 0)
    (Agent34PhysicalUnits.omega_nonzero 0)
    generic_eta_den_nonzero Agent34PhysicalUnits.actual_ccd_nonzero

end
end Brent.Paper2.Nonlinear.Agent52PhysicalUnits
