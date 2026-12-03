import Brent.Paper2.Nonlinear.GraphCertificate
import Brent.Paper2.Nonlinear.GraphSampleRankRegularity
import Brent.Paper2.Nonlinear.GraphAnchorFinalChord
import Brent.Paper2.Nonlinear.GraphSecantCurveMembership
import Brent.Paper2.Nonlinear.GraphAnchorSampleDeterminant
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsGraph

/-! Exact C161 curve samples by the chord construction. Residue
computations certify only denominators and the interpolation minor.
Every curve equation is proved in the original characteristic-zero
field by a polynomial identity. The exceptional point (-1,0) is
used only as a chord seed, never as a regular moved donor. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open GraphAxisCertificate ModularRegularAt
noncomputable section


section OriginalField
open RankSource
open RankPhysical (gauge_regular z_regular)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The actual six original-source samples, with characteristic-zero
curve identities and a nonzero interpolation determinant. -/
theorem actual_sample_certificate (o : Fin 2) :
    (∀ i : Fin 6, onCurve base.z (gauge base).h (gauge base).d
      (samples base.z (gauge base).h (gauge base).d i)) ∧
    (sampleMatrix base.z (gauge base).h (gauge base).d).det≠0 := by
  let z := base.z
  let h := (gauge base).h
  let d := (gauge base).d
  let z0 := anchor.z
  let h0 := (gauge anchor).h
  let d0 := (gauge anchor).d
  obtain ⟨_,_,_,_,_,hh,hd,_,_,_⟩ := gauge_regular o
  have hz := z_regular o
  have hs : ∀ i : Fin 6, PointAt (ctx o) (samples z h d i) (samples z0 h0 d0 i) :=
    samples_at_of_residue_rank (ctx o) hz hh hd
      original_anchor_sample_det_ne original_anchor_final_chord_ne
  constructor
  · intro i
    exact samples_onCurve z h d i
  · exact sampleMatrix_det_ne_of_regular (ctx o) hs original_anchor_sample_det_ne

end OriginalField
end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
