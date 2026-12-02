import Brent.Paper2.Nonlinear.MovingReferenceTransport

/-! Full regular transport of the affine inverse pencil. The trace
and inverse-slope velocities are obtained from their original formulas,
using the already transported reference inverse and Gram solution. -/
namespace Brent.Paper2.Nonlinear.MovingReferenceTransport
open Receiving Receiving.Agent26CrossBoundary Receiving.FirstJetPath
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
open Agent49CrossRigidityFixedField
open Agent2RegularRootJet (localJet)
open ModularRegularAt
open PhysicalReference (refA refS refJ1)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq F6 := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Transport the trace and the complete affine inverse slope together.
The hypotheses are precisely the constant reference and Gram units. -/
theorem inverse_slope_transport {x : K} {a : E}
    (hx : At (ctx o) x a) (h : Agent27RankReference.RefAt o x a)
    (haR : (PhysicalReference.refR anchor a).det≠0)
    (haL : ((PhysicalReference.refR anchor a).transpose*
      PhysicalSource.Om anchor.physical).det≠0)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩)
    (hzR : (PhysicalReference.refR (physicalBase o) z).det≠0)
    (hzL : ((PhysicalReference.refR (physicalBase o) z).transpose*
      PhysicalSource.Om (physicalBase o).physical).det≠0) :
    transport (ctx o) (localJet o) h.s=movingS (physicalBase o) z dz ∧
    transportMatrix (ctx o) (localJet o) h.j1=movingJ1 (physicalBase o) z dz := by
  let C := ctx o
  let f := localJet o
  let hA : MatAt C (refA base x) (refA anchor a) :=
    cache C (matrix_mul C h.u h.j0)
  have hAj : transportMatrix C f hA=movingA (physicalBase o) z dz := by
    rw [transportMatrix_congr C f hA (matrix_mul C h.u h.j0)
      (by simp only [refA,cache_eq]),transportMatrix_mul,
      direction_transport o hx h haL z dz hxjet hzL,
      inverse_transport o hx h haR z dz hxjet hzR]
    rfl
  obtain ⟨M,hMe,_⟩ := matrix_lift C hA
  have hMf : M.map f=movingA (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f hA M hMe,hAj]
  have hhalf : At C (1/2 : K) (1/2 : E) :=
    ModularRegularAt.div C (one C) (nat C 2) (by decide)
  let half := lift C hhalf
  have hhalfe : emb o half=(1/2 : K) := lift_emb C hhalf
  have hhalff : f half=constantJet (1/2 : L o) := by
    change Agent2RegularRootJet.value o hhalf=_
    rw [Agent2RegularRootJet.value_fixed o hhalf (1/2 : F6) (by simp)]
    simp only [map_div₀,map_one,map_ofNat]
  let S := Agent59JetSpectral.halfTrace half M
  have hSe : emb o S=refS base x := by
    rw [show S=Agent59JetSpectral.halfTrace half M from rfl,
      Agent59JetSpectral.halfTrace_map,hhalfe,hMe]
    unfold Agent59JetSpectral.halfTrace refS
    ring
  have hSj : transport C f h.s=movingS (physicalBase o) z dz := by
    rw [transport_of_lift C f h.s S hSe]
    rw [show S=Agent59JetSpectral.halfTrace half M from rfl,
      Agent59JetSpectral.halfTrace_map,hhalff,hMf]
    rfl
  refine ⟨hSj,?_⟩
  let hV := matrix_mul C h.j0
    (matrix_sub C (matrix_smul C h.s (matrix_one C)) hA)
  have hJV : refJ1 base x=
      PhysicalReference.refJ0 base x*(refS base x • 1-refA base x) := by
    simp only [refJ1,cache_eq]
  rw [transportMatrix_congr C f h.j1 hV hJV]
  simp only [hV,transportMatrix_mul,transportMatrix_sub,
    transportMatrix_smul,transportMatrix_one]
  rw [inverse_transport o hx h haR z dz hxjet hzR,hSj,hAj]
  rfl

/-- Both selected affine inverse pencils have their actual moving
slopes. No derivative hypothesis or spectral replacement is used. -/
theorem actual_inverse_slope_pair :
    transportMatrix (ctx o) (localJet o) (Agent27RankReference.left_regular o).j1=
      movingJ1 (physicalBase o) (graphRoot o)
        (rootDot (PhysicalReference.rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o)) ∧
    transportMatrix (ctx o) (localJet o) (Agent27RankReference.right_regular o).j1=
      movingJ1 (physicalBase o) (graphOther o)
        (rootDot (PhysicalReference.rulingRatio (physicalBase o))
          (graphOther o) (graphRoot o)) := by
  let op := Receiving.Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  constructor
  · exact (inverse_slope_transport o (first_regular o)
      (Agent27RankReference.left_regular o)
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (left_root_transport o) op.refL op.gramL).2
  · exact (inverse_slope_transport o (Agent27RankReference.second_regular o)
      (Agent27RankReference.right_regular o)
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (right_root_transport o) op.refR op.gramR).2

end
end Brent.Paper2.Nonlinear.MovingReferenceTransport
