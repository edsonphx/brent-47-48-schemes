import Brent.Paper2.Archive.Ambient.NormalDerivative

/-! Actual scheme-theoretic normal elimination on the unrestricted
formal source with normal extension. The two rank certificates now
discharge the unit-normal-matrix hypothesis. The comparison with the
original ambient coordinate ring still uses the full symmetry chart
and its formal inverse. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential SeriesJets
open Brent.Paper2.Ambient
open scoped BigOperators

noncomputable def minor : Matrix Normal Normal Rat :=
  (normalQ.submatrix normalRows normalCols).transpose

theorem minor_unit : IsUnit minor.det := by
  rw [minor,Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr normal_minor

theorem exists_division :
    ∃ D : Matrix Normal Normal S, IsUnit D.det ∧
      D.mulVec (NormalSlice.normal (k:=Rat) (σ:=Source))=projection := by
  obtain ⟨D,hD⟩ := NormalCoefficients.normal_division projection projection_restrict
  refine ⟨D,?_,hD⟩
  apply isUnit_iff_constantCoeff.mpr
  have hC := NormalCoefficients.constant_matrix projection D hD
  have he : D.map constantCoeff=minor := by
    rw [hC]
    ext i j
    exact first_projection i j
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he]
  exact minor_unit

theorem normals_in_ideal (j : Normal) :
    X (Sum.inr j : Params)∈Closure.equationsIdeal F := by
  obtain ⟨D,hD,hproj⟩ := exists_division
  have hn := Closure.normal_mem_of_projected_residual projection
    (NormalSlice.normal (k:=Rat) (σ:=Source)) (1 : Matrix Normal Normal S) D hD
    (by rw [Matrix.one_mulVec,hproj]) j
  have hle : Closure.equationsIdeal projection≤Closure.equationsIdeal F :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact projection_mem i)
  exact hle hn

theorem ker_in_ideal : RingHom.ker q≤Closure.equationsIdeal F := by
  rw [q,NormalSlice.ker_restrict]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact normals_in_ideal i

/-- Eliminate all 1805 normal coordinates from the actual extended
source, preserving the nilpotent structure of the formal scheme. -/
noncomputable def eliminated :
    (S ⧸ Closure.equationsIdeal F) ≃+*
      (MvPowerSeries Source Rat ⧸ Closure.equationsIdeal (q ∘ c0)) :=
  QuotientTransfer.quotientEquiv q _ _ NormalSlice.restrict_surjective
    ker_in_ideal restricted_ideal_eq

end Brent.Paper2.Archive.AmbientChart.FormalSource
