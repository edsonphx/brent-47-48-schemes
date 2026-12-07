import Brent.Paper2.Nonlinear.GraphGaugeCore
import Brent.Paper2.Nonlinear.GraphSecantDeterminant
import Mathlib.Algebra.Field.ZMod

/-! A small exact nonvanishing certificate for the original graph
anchor and its six ordered chord samples. The displayed tuple is the
unchanged `RankSource.anchor` value; keeping it explicit separates this
finite arithmetic check from the mixed-characteristic localization.
No characteristic-zero vanishing is inferred from the residue.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate

local instance : Fact (Nat.Prime 1021) := ⟨by decide +kernel⟩

/-- The original anchor sample matrix is nonsingular, by the exact
chord determinant formula and scalar arithmetic in the residue field. -/
theorem original_anchor_sample_det_ne :
    let b : GraphBase (ZMod 1021) := ⟨3,5,6,3,-6,-5/2⟩
    (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0 := by
  dsimp only
  rw [sampleMatrix_det_chord_factors]
  decide +kernel

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
