import Brent.Paper2.Nonlinear.Agent51GraphBoundaryCentralizer

/-! Lift the certified graph boundary units to the first-order
boundary algebra. This removes all separate determinant assumptions
from the finite odd cancellation for an actual graph jet. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundary
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open CrossProjectorBinding (Even8 blockAt8)
open CrossPolynomialOperator (block other)
open Receiving.Agent32OddInterior (Odd8)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq Agent27RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem dual_unit_of_value {R : Type*} [CommRing R]
    (a : DualNumber R) (ha : IsUnit a.fst) : IsUnit a := by
  obtain ⟨u,hu⟩ := ha
  let v : R := ↑u⁻¹
  have hv : a.fst*v=1 := by rw [← hu]; exact Units.mul_inv u
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨v,-v^2*a.snd⟩,?_⟩
  apply TrivSqZeroExt.ext
  · exact hv
  · change _ = 0
    simp only [DualNumber.snd_mul,smul_eq_mul]
    linear_combination -(v*a.snd)*hv

theorem matrix_jet_unit {R : Type*} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) (DualNumber R))
    (ha : IsUnit (A.map (dualFst (R:=R)))) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply dual_unit_of_value
  change IsUnit ((dualFst (R:=R)) A.det)
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  exact (Matrix.isUnit_iff_isUnit_det _).mp ha

def graphX : Mat8 (GraphBoundary o) :=
  (Receiving.X (physicalBase o)).map (ofGraph o)
def graphY : Mat8 (GraphBoundary o) :=
  (Receiving.DonorCompatibility.normD (graphSource o) 3).map (ofGraph o)
def graphD : Mat8 (GraphBoundary o) :=
  (PhysicalSource.D (physicalBase o).physical 1).map (ofGraph o)

theorem graphD_unit : IsUnit (graphD o) := by
  have hd : (PhysicalSource.D (physicalBase o).physical 1).det≠0 := by
    rw [physicalBase,Agent31GraphRankPhysical.physical_map,
      Agent31GraphRankPhysical.donor_map,← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact fun h => Agent31GraphRankPhysical.donor1_ne o
      ((baseFieldMap o).injective (by simpa using h))
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [graphD,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact (isUnit_iff_ne_zero.mpr hd).map (ofGraph o)

theorem graphY_block_unit : IsUnit (blockAt8 (graphY o) 0 1) := by
  let Y := Receiving.DonorCompatibility.normD (graphSource o) 3
  have h : ModularRegularAt.MatAt (context o) (blockAt8 Y 0 1)
      (blockAt8 (witnessDonor 3) 0 1) := by
    intro i j
    exact normD_regular o 3 (Fin.ofNat 8 i.val) (Fin.ofNat 8 (4+j.val))
  have hw : (blockAt8 (witnessDonor 3) 0 1).det≠0 := by decide
  have hd := regular_ne o (ModularRegularAt.matrix_det (context o) h) hw
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  change IsUnit (((blockAt8 Y 0 1).map (ofGraph o)).det)
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact (isUnit_iff_ne_zero.mpr hd).map (ofGraph o)

/-- Graph boundary cancellation to first order with the actual
certified constant matrices. All determinants are supplied by the
graph certificates; only genuine physical jet identities remain. -/
theorem graph_finite_proportional_jet
    (ch : Fin 2)
    (X Y H J N0 N1 T0 T1 D : Mat8 (DualNumber (GraphBoundary o)))
    (hx : X.map dualFst=graphX o)
    (hy : Y.map dualFst=graphY o)
    (hh : H.map dualFst=graphH o (other ch))
    (hj : J.map dualFst=graphJ o ch)
    (ht : T1.map dualFst=graphDonor o)
    (hd : D.map dualFst=graphD o)
    (hn0 : N0=T0*D) (hn1 : N1=T1*D)
    (ho0 : Odd8 N0) (ho1 : Odd8 N1)
    (hXe : Even8 X)
    (hX0 : Commute X T0) (hX1 : Commute X T1)
    (hY0 : Commute Y T0) (hY1 : Commute Y T1)
    (hc0 : CommutatorIdentities.cross H J N0=0)
    (hc1 : CommutatorIdentities.cross H J N1=0) :
    ∃ a : DualNumber (GraphBoundary o),N0=a • N1 := by
  have hTunit : IsUnit T1 := matrix_jet_unit T1 (ht ▸ graphDonor_unit o)
  have hDunit : IsUnit D := matrix_jet_unit D (hd ▸ graphD_unit o)
  have hJunit : IsUnit J := matrix_jet_unit J (hj ▸ graphJ_unit o ch)
  have hYunit : IsUnit (blockAt8 Y 0 1) := by
    apply matrix_jet_unit
    change IsUnit (blockAt8 (Y.map dualFst) 0 1)
    rw [hy]
    exact graphY_block_unit o
  have hm (g : Fin 2) : IsUnit (BoundaryCentralizerRank.minor
      (block X g) (block (H*J) g)).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply matrix_jet_unit
    rw [BoundaryCentralizerRank.minor_map,CrossPolynomialOperator.map_block,
      CrossPolynomialOperator.map_block,Matrix.map_mul,hx,hh,hj]
    exact centralizer_minor_unit o ch g
  have hcross (N : Mat8 (DualNumber (GraphBoundary o)))
      (h : CommutatorIdentities.cross H J N=0) : Commute (H*J) (N*J) := by
    show (H*J)*(N*J)=(N*J)*(H*J)
    have he := sub_eq_zero.mp h
    simpa only [mul_assoc] using congrArg (fun M => M*J) he
  exact finite_proportional_of_units_ratio_even X Y (H*J) J N0 N1 T0 T1 D
    hTunit hDunit hJunit hn0 hn1 ho0 ho1 hXe
    hYunit
    hX0 hX1 hY0 hY1 (hcross N0 hc0) (hcross N1 hc1) hm

/-- Odd commutation follows from the stronger scalar proportionality. -/
theorem graph_finite_odd_jet_ratio_even
    (ch : Fin 2)
    (X Y H J N0 N1 T0 T1 D : Mat8 (DualNumber (GraphBoundary o)))
    (hx : X.map dualFst=graphX o)
    (hy : Y.map dualFst=graphY o)
    (hh : H.map dualFst=graphH o (other ch))
    (hj : J.map dualFst=graphJ o ch)
    (ht : T1.map dualFst=graphDonor o)
    (hd : D.map dualFst=graphD o)
    (hn0 : N0=T0*D) (hn1 : N1=T1*D)
    (ho0 : Odd8 N0) (ho1 : Odd8 N1)
    (hXe : Even8 X)
    (hX0 : Commute X T0) (hX1 : Commute X T1)
    (hY0 : Commute Y T0) (hY1 : Commute Y T1)
    (hc0 : CommutatorIdentities.cross H J N0=0)
    (hc1 : CommutatorIdentities.cross H J N1=0) :
    CommutatorIdentities.odd N0 N1 J=0 := by
  obtain ⟨a,ha⟩ := graph_finite_proportional_jet o ch X Y H J N0 N1 T0 T1 D
    hx hy hh hj ht hd hn0 hn1 ho0 ho1 hXe hX0 hX1 hY0 hY1 hc0 hc1
  unfold CommutatorIdentities.odd
  simp only [ha,Matrix.smul_mul,Matrix.mul_smul,sub_self]

/-- Compatibility interface; the moving reference parity assumptions are redundant. -/
theorem graph_finite_odd_jet
    (ch : Fin 2)
    (X Y H J N0 N1 T0 T1 D : Mat8 (DualNumber (GraphBoundary o)))
    (hx : X.map dualFst=graphX o)
    (hy : Y.map dualFst=graphY o)
    (hh : H.map dualFst=graphH o (other ch))
    (hj : J.map dualFst=graphJ o ch)
    (ht : T1.map dualFst=graphDonor o)
    (hd : D.map dualFst=graphD o)
    (hn0 : N0=T0*D) (hn1 : N1=T1*D)
    (ho0 : Odd8 N0) (ho1 : Odd8 N1)
    (hXe : Even8 X) (hHe : Even8 H) (hJe : Even8 J)
    (hX0 : Commute X T0) (hX1 : Commute X T1)
    (hY0 : Commute Y T0) (hY1 : Commute Y T1)
    (hc0 : CommutatorIdentities.cross H J N0=0)
    (hc1 : CommutatorIdentities.cross H J N1=0) :
    CommutatorIdentities.odd N0 N1 J=0 := by
  exact graph_finite_odd_jet_ratio_even o ch X Y H J N0 N1 T0 T1 D
    hx hy hh hj ht hd hn0 hn1 ho0 ho1 hXe hX0 hX1 hY0 hY1 hc0 hc1

end
end Brent.Paper2.Nonlinear.Agent51GraphBoundary
