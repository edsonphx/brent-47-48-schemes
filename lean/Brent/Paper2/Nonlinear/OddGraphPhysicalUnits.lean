import Brent.Paper2.Nonlinear.ComplementBindingClearing
import Brent.Paper2.Nonlinear.OddRankMixing
import Brent.Paper2.Nonlinear.GraphRankPhysical
import Brent.Paper2.Nonlinear.MarkedDescentPencils
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsCubic

namespace Brent.Paper2.Nonlinear.OddGraphPhysicalUnits

open Receiving PhysicalSource
open RankSource (base firstRoot secondRoot)
open OrderedCoverPhysicalUnits (orderedInput)

noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem odd_eta_anchor_ne :
    EtaArchive.denominator OddRankSource.anchor.A
      OddRankSource.anchor.T OddRankSource.anchor.s
      OddRankSource.anchor.r OddRankSource.anchor.z
      OddRankSource.anchor.physical.w ≠ 0 := by
  decide +kernel

theorem generic_eta_den_nonzero :
    EtaDivisionData.etaDen base.physical ≠ 0 := by
  obtain ⟨r, he, hm⟩ := OddRankMixing.denominator_regular ()
  intro hz
  have hz' : OddRankSource.emb () r = 0 := by
    rw [he]
    change EtaArchive.denominator base.physical.A base.physical.T
      base.physical.s base.physical.r base.physical.z base.physical.w = 0
    rw [EtaDivisionData.etaDen_binding]
    exact hz
  have hr : r = 0 :=
    OddRankSource.emb_inj () (hz'.trans (map_zero _).symm)
  exact odd_eta_anchor_ne (by rw [← hm, hr, map_zero])

theorem etaDen_map {F G : Type*} [Field F] [Field G]
    [CharZero F] [CharZero G] [DecidableEq F] [DecidableEq G]
    (f : F →+* G) (b : PhysicalSource.Base F) :
    f (EtaDivisionData.etaDen b) =
      EtaDivisionData.etaDen (GraphRankPhysical.mapPhysical f b) := by
  rw [← EtaDivisionData.etaDen_binding, ← EtaDivisionData.etaDen_binding]
  exact MarkedDescentPencils.denominator_map f b.A b.T b.s b.r b.z b.w

local instance (o : Fin 2) :
    DecidableEq (GraphRankLocal.L o) := Classical.decEq _

theorem graph_eta_den_nonzero (o : Fin 2) :
    EtaDivisionData.etaDen (GraphRankPhysical.physicalBase o).physical ≠ 0 := by
  rw [GraphRankPhysical.physicalBase,
    GraphRankPhysical.physical_map, ← etaDen_map]
  intro hz
  exact generic_eta_den_nonzero
    ((RankGraph.baseFieldMap o).injective (hz.trans (map_zero _).symm))

theorem genericLrow_nonzero :
    (ActualDonorDivision.Lrow base 1).det ≠ 0 := by
  rw [ActualDonorDivision.Lrow, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0)

theorem generic_clearedAxis_zero_iff (h : Fin 2) :
    CrossBoundary.clearedAxis base firstRoot secondRoot h = 0 ↔
      ActualCrossReduction.leftMatrix base (orderedInput 0 0)
        firstRoot secondRoot h 0 = 0 :=
  CrossComplement.clearedAxis_zero_iff
    (OrderedCoverPhysicalUnits.actual_openChart 0 0) h
    (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0)
    generic_eta_den_nonzero OrderedCoverPhysicalUnits.actual_ccd_nonzero

end
end Brent.Paper2.Nonlinear.OddGraphPhysicalUnits
