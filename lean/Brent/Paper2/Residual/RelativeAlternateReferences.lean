import Brent.Paper2.Residual.RelativeMovingFrames

/-! Four alternate-mode groups: perform the moving first-mode
change as a common right multiplication, and divide exactly the
four vanishing columns. This construction uses the actual receiver,
not a tangent approximation. The raw reference may be singular
on h=0 and is never inverted in the completed local ring. -/
namespace Brent.Paper2.Residual.RelativeAlternateReferences
open scoped BigOperators
open MvPowerSeries
open RelativePivotHull (Hull divisor)
open RelativeMovingFrames
open RelativePhysicalError (combine permute)
open RelativeActualTensor (pair)
open RelativeReferenceLift
open RationalAnchor (I mode)
noncomputable section

abbrev M := Matrix I I Hull

/-- Only the restriction of the column annihilator is prescribed.
For the alternate groups its normal velocity is chosen to be zero,
exactly as in the rational reference certificate. This lift need
not be the same as either of the two moving target row frames. -/
def alternateFrame (s : RelativeDivisor.CompatibleSource) :
    Matrix (Fin 4) I Hull :=
  liftFrame ((physicalFrame s 0).map divisor) 0

theorem alternateFrame_restrict (s : RelativeDivisor.CompatibleSource) :
    (alternateFrame s).map divisor=(physicalFrame s 0).map divisor :=
  liftFrame_restrict _ _

theorem alternateFrame_mark (s : RelativeDivisor.CompatibleSource) :
    (alternateFrame s).map constantCoeff=upperSelect Rat := by
  rw [alternateFrame,liftFrame_mark]
  ext i j
  rw [Matrix.map_apply,Matrix.map_apply,divisor_mark]
  exact congrFun (congrFun (RelativeMovingFrames.frame_mark s 0) i) j

theorem alternateFrame_snd (s : RelativeDivisor.CompatibleSource) (i : Fin 4) (j : I) :
    (RelativeNormal.hullJet (alternateFrame s i j)).snd=0 :=
  liftFrame_snd _ _ i j

def columnFrame (s : RelativeDivisor.CompatibleSource) : M :=
  fun i j => if h : j.val<4 then alternateFrame s ⟨j.val,h⟩ i
    else if i=j then 1 else 0

theorem columnFrame_mark (s : RelativeDivisor.CompatibleSource) :
    (columnFrame s).map constantCoeff=1 := by
  ext i j
  unfold columnFrame
  split
  · rename_i h
    have he := congrFun (congrFun (alternateFrame_mark s) ⟨j.val,h⟩) i
    simpa [upperSelect,Matrix.one_apply,Fin.ext_iff,eq_comm] using he
  · split <;> simp_all [Matrix.one_apply]

theorem columnFrame_unit (s : RelativeDivisor.CompatibleSource) :
    IsUnit (columnFrame s) :=
  reference_unit _ (by rw [columnFrame_mark]; exact isUnit_one)

def frame (g : Fin 9) : Matrix (Fin 4) I Hull :=
  (Matrix.of (RationalAnchor.W g)).map C

theorem frame_mark (g : Fin 9) :
    (frame g).map constantCoeff=Matrix.of (RationalAnchor.W g) := by
  ext i j; simp [frame]

def raw (g : Fin 9) (k : Fin 4) : M :=
  combine g (frame g) (pair 0) k

def changed (s : RelativeDivisor.CompatibleSource) (g : Fin 9) (k : Fin 4) : M :=
  raw g k*columnFrame s

/-- The first four columns in an alternate mode are the moving
annihilator applied to the original receiver flattening, followed
by the chosen four-row contraction. -/
theorem changed_first (s : RelativeDivisor.CompatibleSource)
    (g : Fin 9) (hg : mode g=1 ∨ mode g=2)
    (k : Fin 4) (i j : I) (hj : j.val<4) :
    changed s g k i j=
      ∑ l : I, frame g k l*
        (alternateFrame s*physicalReceiver)
          ⟨j.val,hj⟩ (if mode g=1 then RelativeFrameAt.entryIndex l i
            else RelativeFrameAt.entryIndex i l) := by
  rcases hg with hg|hg
  · have hn : mode g≠0 := by omega
    simp only [changed,raw,combine,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,columnFrame,dif_pos hj,permute,
      hn,if_false,hg,if_true,physicalReceiver,RelativeTransport.full,
      RelativeFrameAt.entryIndex_left,RelativeFrameAt.entryIndex_right]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  · have hn : mode g≠0 := by omega
    have hn' : mode g≠1 := by omega
    simp only [changed,raw,combine,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,columnFrame,dif_pos hj,permute,
      hn,hn',if_false,hg,physicalReceiver,RelativeTransport.full,
      RelativeFrameAt.entryIndex_left,RelativeFrameAt.entryIndex_right]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring

theorem changed_divisor (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : mode g=1 ∨ mode g=2)
    (k : Fin 4) (i j : I) (hj : j.val<4) :
    divisor (changed s g k i j)=0 := by
  rw [changed_first s g hg k i j hj,map_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [map_mul]
  have ha : (alternateFrame s*physicalReceiver).map divisor=0 := by
    rw [Matrix.map_mul,alternateFrame_restrict,← Matrix.map_mul]
    exact annihilate_divisor P hP s hs 0
  have he := congrFun (congrFun ha
    ⟨j.val,hj⟩) (if mode g=1 then RelativeFrameAt.entryIndex l i
      else RelativeFrameAt.entryIndex i l)
  change divisor ((alternateFrame s*physicalReceiver) ⟨j.val,hj⟩ _)=0 at he
  rw [he,mul_zero]

def regular (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : mode g=1 ∨ mode g=2) (k : Fin 4) : M :=
  regularColumns (changed s g k) (changed_divisor P hP s hs g hg k)

theorem regular_binding (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : mode g=1 ∨ mode g=2) (k : Fin 4) :
    regular P hP s hs g hg k*Matrix.diagonal columnScale=
      raw g k*columnFrame s :=
  regularColumns_spec _ _

/-- Cancel the common right normalization without ever dividing by
the transverse parameter inside the hull. In particular the
normalized ratio from divided columns acts on the actual raw
reference matrix, even when the latter is singular on the divisor. -/
theorem ratio_binding (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : mode g=1 ∨ mode g=2) (k : Fin 4)
    (hU : IsUnit (regular P hP s hs g hg 0)) :
    (regular P hP s hs g hg k*(↑hU.unit⁻¹ : M))*raw g 0=raw g k := by
  let F := regular P hP s hs g hg k*(↑hU.unit⁻¹ : M)
  have hf : F*regular P hP s hs g hg 0=regular P hP s hs g hg k := by
    dsimp [F]
    rw [← hU.unit_spec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  have h : (F*raw g 0)*columnFrame s=raw g k*columnFrame s := by
    rw [Matrix.mul_assoc,← regular_binding P hP s hs g hg 0,← Matrix.mul_assoc,
      hf,regular_binding P hP s hs g hg k]
  let u := (columnFrame_unit s).unit
  have hu : (u : M)=columnFrame s := (columnFrame_unit s).unit_spec
  rw [← hu] at h
  have hc := congrArg (fun m : M => m*(↑u⁻¹ : M)) h
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using hc

end
end Brent.Paper2.Residual.RelativeAlternateReferences
