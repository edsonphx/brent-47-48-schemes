import Brent.Paper2.Nonlinear.SourceAlternating
import Brent.Paper2.Residual.ActualAlternateMarks

/-! Integration of the two conflicting workstream snapshots.
The alternating coefficient correction is checked against the
actual numerator, not selected by author. The two alternate
column frames agree on the entire divisor, and their divided
references differ by an invertible common right change of basis.
Thus both original constructions lead to the same normalized ratios. -/

namespace Brent.Paper2.Nonlinear.SourceAlternatingIntegration
open PhysicalSource SourceAlternating

def testBase : Base Rat := ⟨2,3,2,1,1,2⟩

/-- Both competing expressions can be tested against the same
uncancelled polynomial identity. The old extra A is false. -/
theorem corrected_coefficient :
    testBase.r*zNumer testBase 0 1=
      zNumer testBase 2 3*(-4*(testBase.A+1)*k testBase*testBase.s*testBase.r) := by
  exact z_factor_entry testBase 0 1

theorem exact_numerator :
    testBase.r*zNumer testBase 0 1=(-123177998592 : Rat) := by decide

theorem legacy_numerator :
    zNumer testBase 2 3*
      (-4*testBase.A*(testBase.A+1)*k testBase*testBase.s*testBase.r)=
      (-246355997184 : Rat) := by decide

theorem legacy_coefficient_false :
    testBase.r*zNumer testBase 0 1≠
      zNumer testBase 2 3*
      (-4*testBase.A*(testBase.A+1)*k testBase*testBase.s*testBase.r) := by
  rw [exact_numerator,legacy_numerator]
  norm_num

end Brent.Paper2.Nonlinear.SourceAlternatingIntegration

namespace Brent.Paper2.Residual.AlternateFrameIntegration
open scoped BigOperators
open MvPowerSeries
open RelativePivotHull (Hull divisor)
open RelativeReferenceLift
open RelativeAlternateReferences
open RelativeMovingFrames (physicalFrame upperSelect)
open RelativeParameter (parameter parameter_nonzero)
open RationalAnchor (I mode)
noncomputable section

/-- The old graph-family lift used by the absolute descent branch. -/
def movingColumnFrame (s : RelativeDivisor.CompatibleSource) : M :=
  fun i j => if h : j.val<4 then physicalFrame s 0 ⟨j.val,h⟩ i
    else if i=j then 1 else 0

theorem movingColumnFrame_mark (s : RelativeDivisor.CompatibleSource) :
    (movingColumnFrame s).map constantCoeff=1 := by
  ext i j
  unfold movingColumnFrame
  split
  · rename_i hj
    have he := congrFun (congrFun (RelativeMovingFrames.frame_mark s 0)
      ⟨j.val,hj⟩) i
    simpa [upperSelect,Matrix.one_apply,Fin.ext_iff,eq_comm] using he
  · split <;> simp_all [Matrix.one_apply]

theorem movingColumnFrame_unit (s : RelativeDivisor.CompatibleSource) :
    IsUnit (movingColumnFrame s) :=
  reference_unit _ (by rw [movingColumnFrame_mark]; exact isUnit_one)

/-- Equality over the complete nine-variable divisor, rather than
just agreement at the marked point. -/
theorem column_restrict_eq (s : RelativeDivisor.CompatibleSource) :
    (columnFrame s).map divisor=(movingColumnFrame s).map divisor := by
  ext i j
  unfold columnFrame movingColumnFrame
  split
  · rename_i hj
    exact congrFun (congrFun (alternateFrame_restrict s) ⟨j.val,hj⟩) i
  · rfl

theorem column_difference (s : RelativeDivisor.CompatibleSource) :
    ∃ D : M, columnFrame s=movingColumnFrame s+parameter • D := by
  have hz : (columnFrame s-movingColumnFrame s).map divisor=0 := by
    rw [Matrix.map_sub,column_restrict_eq,sub_self]
  refine ⟨dividedMatrix _ hz,?_⟩
  have h := dividedMatrix_spec _ hz
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

def movingChanged (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) : M :=
  raw g k*movingColumnFrame s

variable (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : mode g=1 ∨ mode g=2)

theorem movingChanged_restrict (k : Fin 4) :
    (movingChanged s g k).map divisor=(changed s g k).map divisor := by
  unfold movingChanged changed
  rw [Matrix.map_mul,Matrix.map_mul,column_restrict_eq]

theorem movingChanged_divisor (k : Fin 4) (i j : I) (hj : j.val<4) :
    divisor (movingChanged s g k i j)=0 := by
  have h := congrFun (congrFun (movingChanged_restrict s g k) i) j
  exact h.trans (changed_divisor P hP s hs g hg k i j hj)

def movingRegular (k : Fin 4) : M :=
  regularColumns (movingChanged s g k) (movingChanged_divisor P hP s hs g hg k)

theorem movingRegular_binding (k : Fin 4) :
    movingRegular P hP s hs g hg k*Matrix.diagonal columnScale=
      raw g k*movingColumnFrame s :=
  regularColumns_spec _ _

/-- The common diagonal parameter is cancellable in the integral
hull even though it is not a unit there. -/
theorem columnScale_nonzero (i : I) : columnScale i≠0 := by
  unfold columnScale
  split
  · exact parameter_nonzero
  · exact one_ne_zero

theorem diagonal_det_nonzero :
    (Matrix.diagonal columnScale).det≠0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => columnScale_nonzero i)

/-- Equality of the two determinant products before cancellation.
It makes no assumption that the old divided reference was already
a unit. -/
theorem reference_det_balance :
    (movingRegular P hP s hs g hg 0).det*(columnFrame s).det=
      (regular P hP s hs g hg 0).det*(movingColumnFrame s).det := by
  let D := Matrix.diagonal columnScale
  have h₁ := congrArg Matrix.det (movingRegular_binding P hP s hs g hg 0)
  have h₂ := congrArg Matrix.det (regular_binding P hP s hs g hg 0)
  simp only [Matrix.det_mul] at h₁ h₂
  apply mul_right_cancel₀ diagonal_det_nonzero
  calc
    _ = ((movingRegular P hP s hs g hg 0).det*D.det)*(columnFrame s).det := by
      dsimp [D]; ring
    _ = (raw g 0).det*(movingColumnFrame s).det*(columnFrame s).det := by rw [h₁]
    _ = ((raw g 0).det*(columnFrame s).det)*(movingColumnFrame s).det := by ring
    _ = ((regular P hP s hs g hg 0).det*D.det)*(movingColumnFrame s).det := by rw [h₂]
    _ = _ := by dsimp [D]; ring

/-- Transfer the actual reference-unit certificate to the old lift.
Both constructions are retained, and neither needs a separate
numerical determinant calculation. -/
theorem movingRegular_unit : IsUnit (movingRegular P hP s hs g hg 0) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have h := ((Matrix.isUnit_iff_isUnit_det _).mp
    (ActualAlternateMarks.regular_unit P hP s hs g hg)).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp (movingColumnFrame_unit s))
  rw [← reference_det_balance P hP s hs g hg] at h
  exact isUnit_of_mul_isUnit_left h

theorem moving_ratio_binding (k : Fin 4) :
    (movingRegular P hP s hs g hg k*
      (↑(movingRegular_unit P hP s hs g hg).unit⁻¹ : M))*raw g 0=raw g k := by
  let U := (movingRegular_unit P hP s hs g hg).unit
  let F := movingRegular P hP s hs g hg k*(↑U⁻¹ : M)
  have hU : (U : M)=movingRegular P hP s hs g hg 0 :=
    (movingRegular_unit P hP s hs g hg).unit_spec
  have hF : F*movingRegular P hP s hs g hg 0=movingRegular P hP s hs g hg k := by
    rw [← hU]
    simp [F,Matrix.mul_assoc,Units.inv_mul]
  have h : (F*raw g 0)*movingColumnFrame s=raw g k*movingColumnFrame s := by
    rw [Matrix.mul_assoc,← movingRegular_binding P hP s hs g hg 0,
      ← Matrix.mul_assoc,hF,movingRegular_binding P hP s hs g hg k]
  let V := (movingColumnFrame_unit s).unit
  have hV : (V : M)=movingColumnFrame s := (movingColumnFrame_unit s).unit_spec
  rw [← hV] at h
  have hc := congrArg (fun X : M => X*(↑V⁻¹ : M)) h
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using hc

theorem cancel_raw_reference (A B : M) (h : A*raw g 0=B*raw g 0) : A=B := by
  have h' := congrArg (fun X : M => X*columnFrame s) h
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← regular_binding P hP s hs g hg 0,
    ← Matrix.mul_assoc,← Matrix.mul_assoc] at h'
  have he : A*regular P hP s hs g hg 0=B*regular P hP s hs g hg 0 := by
    ext i j
    have hh := congrFun (congrFun h' i) j
    rw [Matrix.mul_diagonal,Matrix.mul_diagonal] at hh
    exact mul_right_cancel₀ (columnScale_nonzero j) hh
  let U := (ActualAlternateMarks.regular_unit P hP s hs g hg).unit
  have hu : (U : M)=regular P hP s hs g hg 0 :=
    (ActualAlternateMarks.regular_unit P hP s hs g hg).unit_spec
  rw [← hu] at he
  have hc := congrArg (fun X : M => X*(↑U⁻¹ : M)) he
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using hc

/-- Both development contributors' constructions define the same normalized physical
receiver ratio in the hull. The zero-normal-jet lift is retained
for the marked replay, while the moving lift is available for
geometric descent with exactly the same resulting operator. -/
theorem normalized_ratios_agree (k : Fin 4) :
    movingRegular P hP s hs g hg k*
      (↑(movingRegular_unit P hP s hs g hg).unit⁻¹ : M)=
    regular P hP s hs g hg k*
      (↑(ActualAlternateMarks.regular_unit P hP s hs g hg).unit⁻¹ : M) := by
  apply cancel_raw_reference P hP s hs g hg
  rw [moving_ratio_binding P hP s hs g hg k,
    ActualAlternateMarks.ratio_actual P hP s hs g hg k]

end
end Brent.Paper2.Residual.AlternateFrameIntegration
