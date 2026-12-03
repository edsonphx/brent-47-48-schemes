import Brent.Paper2.Nonlinear.GraphGaugeCore
import Brent.Paper2.Nonlinear.GraphSecantPolynomials
import Mathlib.Algebra.Field.ZMod

/-! Exact final-chord regularity at the original graph anchor.

The fixed tuple is the unchanged original `RankSource.anchor`, stated
explicitly to keep the arithmetic independent of localization. The gauge,
its certified inverse, the ordered chord chain and the penultimate point
are the original definitions. Intermediate equalities share the gauge
invariants and point computation before the final scalar nonzero check.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate

local instance : Fact (Nat.Prime 1021) := ⟨by decide +kernel⟩

/-- Exact trace and determinant of the original anchor gauge. -/
theorem original_anchor_gauge_invariants :
    let b : GraphBase (ZMod 1021) := ⟨3,5,6,3,-6,-5/2⟩
    (gauge b).h=385 ∧ (gauge b).d=280 := by
  decide +kernel

/-- The original penultimate point, after the first three original chords. -/
theorem original_anchor_penultimate_sample :
    let b : GraphBase (ZMod 1021) := ⟨3,5,6,3,-6,-5/2⟩
    p6 b.z (gauge b).h (gauge b).d=(540,372) := by
  dsimp only
  rw [original_anchor_gauge_invariants.1,original_anchor_gauge_invariants.2]
  decide +kernel

/-- The original final leading coefficient is the nonzero residue 279. -/
theorem original_anchor_final_chord_leading :
    let b : GraphBase (ZMod 1021) := ⟨3,5,6,3,-6,-5/2⟩
    chordA b.z (gauge b).h (gauge b).d p1
      (p6 b.z (gauge b).h (gauge b).d)=279 := by
  dsimp only
  rw [original_anchor_penultimate_sample,
    original_anchor_gauge_invariants.1,original_anchor_gauge_invariants.2]
  decide +kernel

/-- The last denominator required for regularity of the original samples. -/
theorem original_anchor_final_chord_ne :
    let b : GraphBase (ZMod 1021) := ⟨3,5,6,3,-6,-5/2⟩
    chordA b.z (gauge b).h (gauge b).d p1
      (p6 b.z (gauge b).h (gauge b).d)≠0 := by
  dsimp only
  rw [original_anchor_final_chord_leading]
  decide +kernel

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
