import Brent.Paper2.Residual.ActualReflectedTarget

/-! Exhaust the nine actual varying target groups. The moving
ones use the cleared donor rank-three determinant theorem, the
reflected one uses the exact transpose-conjugacy, the lower and H
groups use the original canonical pencils, and the four alternate
groups use their actual common right factors. -/
namespace Brent.Paper2.Residual.ActualTargetAlgebra
open scoped BigOperators
open Nonlinear
open RelativeSourceSubstitution (K)
open RelativeGraphSource (Marked referenceBase movingBase reference_marked moving_marked)
open RelativePivotHull (Hull)
open ActualGroupReferences (M PType)
open ActualTargetBinding (fieldY fieldY_unit)
open ActualTargetWordAlgebra
open ActualDonorWordSpan
open ActualCanonicalAlgebra
open ActualTargetPencils
open ActualAlternateTargets
open ActualReflectedTarget
open RationalAnchor (I)
noncomputable section
local notation "β" => referenceBase

theorem donor_good (b : Receiving.GraphBase K) (h : Marked b) :
    Good (donorNorm b) := by
  let a := donorNorm b 0
  let B : Fin 3 → M K := ![1,a,a*a]
  refine ⟨donorNorm_commute b h,⟨B,?_⟩⟩
  intro i j hij
  by_cases hi : 2≤i.val
  · have hj : 2≤j.val := by omega
    obtain ⟨c,hc⟩ := donor_word b h i j hi hj
    exact ⟨c,by simpa [B,a,Fin.sum_univ_succ] using hc⟩
  · have hj : j.val<2 := by omega
    fin_cases i <;> fin_cases j <;> norm_num at hi hj <;>
      simp only [donorNorm_one b h,one_mul,mul_one] <;>
      first | exact mem_basis B 0 | exact mem_basis B 1 | exact mem_basis B 2

theorem donor_raw (b : Receiving.GraphBase K) (h : Marked b) (k : Fin 4) :
    PhysicalSource.D b.physical k=donorNorm b k*PhysicalSource.D b.physical 1 := by
  have hh := DonorAlgebra.reference_right b.physical (unitOpen b h) (delta_nonzero b h)
  have hL : Receiving.inv (PhysicalSource.D b.physical 1)*
      PhysicalSource.D b.physical 1=1 := Matrix.mul_eq_one_comm.mp hh
  unfold donorNorm
  rw [mul_assoc,hL,mul_one]

theorem mix_one (Q : Fin 4 → M K) (k : Fin 4) :
    mix 1 Q k=Q k := by
  simp [mix,Matrix.one_apply,ite_smul]

theorem one_grade (i j : Fin 4) (h : i.val/2≠j.val/2) :
    (1 : Matrix (Fin 4) (Fin 4) K) i j=0 := by
  have hh : i≠j := by intro he; subst j; exact h rfl
  simp [Matrix.one_apply,hh]

theorem moving_good (g : Fin 9) (hg : g=1 ∨ g=2) (hu : IsUnit (fieldY g 0)) :
    Good (norm (fieldY g)) := by
  apply rebase (fieldY g) (donorNorm movingBase) 1
    (PhysicalSource.D movingBase.physical 1) (donor_good movingBase moving_marked)
    one_grade
  · intro k
    rw [moving_pencil g hg,mix_one]
    exact donor_raw movingBase moving_marked k
  · exact hu

theorem H_good (hu : IsUnit (fieldY 3 0)) : Good (norm (fieldY 3)) := by
  apply rebase (fieldY 3) (canonicalQ 0) 1
    ((PhysicalSource.sourceDen β.physical)⁻¹ •
      Spectral.CanonicalTargets.target β.A β.T β.s β.r 0 0)
    (canonical_good 0) one_grade
  · intro k
    rw [H_canonical,mix_one,canonical_raw,Matrix.mul_smul]
  · exact hu

theorem alternate_good (g : Fin 9) (hg : 5≤g.val) (hu : IsUnit (fieldY g 0)) :
    Good (norm (fieldY g)) := by
  apply rebase (fieldY g) (canonicalQ (canonicalIndex g)) 1
    (Spectral.CanonicalTargets.target β.A β.T β.s β.r (canonicalIndex g) 0*
      commonRight g) (canonical_good (canonicalIndex g)) one_grade
  · intro k
    rw [alternate_pencil g hg,mix_one,canonical_raw,mul_assoc]
  · exact hu

def lowerWeights : Matrix (Fin 4) (Fin 4) K :=
  (RelativeMovingFrames.lowerChange K*RelativeFrame.lowerGraph β)*lowerMix

theorem lowerWeights_grade (i j : Fin 4) (h : i.val/2≠j.val/2) :
    lowerWeights i j=0 := by
  have hL : RelativeActualPair.BlockEven 2
      (RelativeMovingFrames.lowerChange K) := by
    intro i j hh
    fin_cases i <;> fin_cases j <;>
      norm_num [RelativeMovingFrames.lowerChange] at hh ⊢
  have hM : RelativeActualPair.BlockEven 2 lowerMix := by
    intro a b hab
    apply lowerMix_grade
    omega
  apply RelativeActualPair.block_mul
    (RelativeActualPair.block_mul hL (RelativeActualPair.lowerGraph_block β)) hM
  omega

theorem mix_comp (U V : Matrix (Fin 4) (Fin 4) K)
    (Q : Fin 4 → M K) (i : Fin 4) :
    mix U (mix V Q) i=mix (U*V) Q i := by
  simp only [mix,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  exact Finset.sum_comm

theorem lower_binding (i : Fin 4) :
    fieldY 0 i=mix lowerWeights lowerQ i*lowerRef := by
  rw [lower_pencil,lowerWeights,← mix_comp]
  unfold OriginalTotal.mix mix
  simp_rw [lower_raw]
  simp only [Finset.sum_mul,Matrix.smul_mul]

theorem lower_actual_good (hu : IsUnit (fieldY 0 0)) : Good (norm (fieldY 0)) :=
  rebase _ _ lowerWeights lowerRef lower_good lowerWeights_grade lower_binding hu

def reflectedNorm (i : Fin 4) : M K :=
  PhysicalSource.R β.physical i*Receiving.inv (PhysicalSource.R β.physical 1)

theorem reflected_reference (hu : IsUnit (fieldY 4 0)) :
    (PhysicalSource.R β.physical 1).det≠0 := by
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [reflected_pencil,PhysicalSource.pair,Matrix.det_smul] at hd
  exact fun h => hd (by simp [h])

theorem reflectedNorm_good (hu : IsUnit (fieldY 4 0)) : Good reflectedNorm := by
  let p := β.physical
  let O := PhysicalSource.Om p
  let Oi := Receiving.inv O
  have ho := ((Matrix.isUnit_iff_isUnit_det _).mp (omega_unit β reference_marked)).ne_zero
  have hO := Receiving.inv_left O ho
  have hOr := Receiving.inv_right O ho
  have hD := DonorAlgebra.reference_right p (unitOpen β reference_marked)
    (delta_nonzero β reference_marked)
  have hR := Receiving.inv_right (PhysicalSource.R p 1) (reflected_reference hu)
  have h (i : Fin 4) :
      reflectedNorm i=Oi*(donorNorm β i).transpose*O :=
    NormalizedPairing.all_normalized p (unitOpen β reference_marked) _ _ _
      hD hR hO i
  rw [show reflectedNorm=(fun i => Oi*(donorNorm β i).transpose*O) from funext h]
  exact conjugate_transpose _ (donor_good β reference_marked) O Oi hOr

def reflectedWeights : Matrix (Fin 4) (Fin 4) K :=
  fun i j => if j=PhysicalSource.pair i then
    if i.val%2=0 then -β.A else 1 else 0

theorem reflectedWeights_grade (i j : Fin 4) (h : i.val/2≠j.val/2) :
    reflectedWeights i j=0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [reflectedWeights,PhysicalSource.pair] at h ⊢

theorem reflected_good (hu : IsUnit (fieldY 4 0)) : Good (norm (fieldY 4)) := by
  apply rebase _ _ reflectedWeights (PhysicalSource.R β.physical 1)
    (reflectedNorm_good hu) reflectedWeights_grade
  · intro i
    rw [reflected_pencil]
    have h (j : Fin 4) :
        reflectedNorm j*PhysicalSource.R β.physical 1=PhysicalSource.R β.physical j := by
      unfold reflectedNorm
      rw [mul_assoc,Receiving.inv_left _ (reflected_reference hu),mul_one]
    fin_cases i <;>
      simp [mix,reflectedWeights,PhysicalSource.pair,Fin.sum_univ_succ,
        Matrix.smul_mul,h,neg_one_smul]
  · exact hu

/-- All nine varying targets, in the actual source fraction field.
Every even quadratic word has coefficients in one three-dimensional
span, and every pair of target ratios commutes. -/
theorem all_good (g : Fin 9) (hu : IsUnit (fieldY g 0)) : Good (norm (fieldY g)) := by
  fin_cases g
  · exact lower_actual_good hu
  · exact moving_good 1 (Or.inl rfl) hu
  · exact moving_good 2 (Or.inr rfl) hu
  · exact H_good hu
  · exact reflected_good hu
  all_goals apply alternate_good _ (by decide) hu

variable (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)

theorem physical_field_good (g : Fin 9) : Good (norm (fieldY g)) :=
  all_good g (fieldY_unit P s hs e he g)

end
end Brent.Paper2.Residual.ActualTargetAlgebra
