import Brent.Paper2.Residual.ActualAggregateCommutation
import Brent.Paper2.Residual.RelativeActualPair

/-! Exact split grading of the actual nine groups. Alternate modes
use the original slice parity on their columns, not the row
parity. The common reference removes this mixed grading. -/
namespace Brent.Paper2.Residual.ActualGroupGrading
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RationalAnchor (I parity mode)
open RelativePivotHull (Hull)
open ActualGroupReferences
open ActualGroupFrames
open ActualAggregateCommutation (emb mapped_unit rawR_unit_field)
open RelativeActualPair (BlockEven block_mul block_sub block_inv_of_left graph_block lowerGraph_block)
open RelativeMovingFrames (undoLower shear refUnit refUnit_val sourceFrame sourceFrame_emb physicalFrame)
open RelativeSourceSubstitution (Source ctx)
open RelativeSpectralCoordinates (Graded graded_mul graded_sub)
noncomputable section

theorem undo_block : BlockEven 2 (undoLower RelativeSourceSubstitution.K) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [undoLower] at h ⊢

theorem shear_block : BlockEven 2 shear := by
  apply block_mul (block_sub (graph_block _) (graph_block _))
  apply block_inv_of_left (A := (refUnit : Matrix (Fin 4) (Fin 4) _))
  · rw [refUnit_val]
    exact lowerGraph_block _
  · exact Units.inv_mul _
  · exact Units.mul_inv _

theorem sumFirst_block : BlockEven 2 (sumFirst RelativeSourceSubstitution.K) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sumFirst] at h ⊢

theorem vertex_block :
    BlockEven 2 (vertex RelativeGraphSource.referenceBase) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [vertex,Receiving.blockdiag] at h ⊢

theorem reflected_block :
    BlockEven 2 (reflectedVertex RelativeGraphSource.referenceBase) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [reflectedVertex,Receiving.blockdiag] at h ⊢

theorem sourceFrame_support (k : Fin 4) (i : I) (h : k.val/2≠parity i) :
    sourceFrame k i=0 := by
  apply ctx.inj
  rw [map_zero,← Matrix.map_apply,sourceFrame_emb]
  unfold RelativeMovingFrames.unmix
  split
  · split
    · rename_i he
      exfalso
      apply h
      simp [parity,ActualAnchor.parity,he]
      omega
    · rfl
  · apply block_mul shear_block undo_block
    simp [parity,ActualAnchor.parity,Fin.ofNat] at h ⊢
    omega

theorem Hframe_support (k : Fin 4) (i : I) (h : k.val/2≠parity i) :
    Hframe k i=0 := by
  apply ctx.inj
  rw [map_zero]
  unfold Hframe join
  split
  · have he := sumFirst_block k (Fin.ofNat 4 i.val)
    have hn : (k.val<2)≠((Fin.ofNat 4 i.val : Fin 4).val<2) := by
      simp [parity,ActualAnchor.parity,Fin.ofNat] at h ⊢
      omega
    have hm : (sumFirst Source).map ctx.emb=sumFirst RelativeSourceSubstitution.K := by
      ext a b; simp [sumFirst,apply_ite]
    rw [← Matrix.map_apply,hm]
    exact he hn
  · have hm : (sumFirst Source*liftMat vertex_regular*undoLower Source).map ctx.emb=
        sumFirst RelativeSourceSubstitution.K*vertex RelativeGraphSource.referenceBase*
          undoLower RelativeSourceSubstitution.K := by
      rw [Matrix.map_mul,Matrix.map_mul,liftMat_emb]
      congr 1
      · congr 1
        ext a b; simp [sumFirst,apply_ite]
      · ext a b; simp [undoLower,apply_ite]
    rw [← Matrix.map_apply,hm]
    apply block_mul (block_mul sumFirst_block vertex_block) undo_block
    simp [parity,ActualAnchor.parity,Fin.ofNat] at h ⊢
    omega

theorem reflected_support (k : Fin 4) (i : I) (h : k.val/2≠parity i) :
    reflectedFrame k i=0 := by
  apply ctx.inj
  rw [map_zero]
  unfold reflectedFrame join
  split
  · rw [Matrix.one_apply]
    split
    · rename_i he
      exfalso
      apply h
      simp [parity,ActualAnchor.parity,Fin.ofNat] at he ⊢
      omega
    · exact map_zero _
  · have hm : (liftMat reflected_regular*undoLower Source).map ctx.emb=
        reflectedVertex RelativeGraphSource.referenceBase*undoLower RelativeSourceSubstitution.K := by
      rw [Matrix.map_mul,liftMat_emb]
      congr 1
      ext a b; simp [undoLower,apply_ite]
    rw [← Matrix.map_apply,hm]
    apply block_mul reflected_block undo_block
    simp [parity,ActualAnchor.parity,Fin.ofNat] at h ⊢
    omega

def rowGrade (i : I) : Nat := i.val/4
def columnGrade (g : Fin 9) (i : I) : Nat :=
  if mode g=0 then rowGrade i else parity i
def sliceGrade (g : Fin 9) (i : I) : Nat :=
  if mode g=0 then parity i else rowGrade i

theorem W_support (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (k : Fin 4) (i : I) (h : sliceGrade g i≠k.val/2) :
    W s g k i=0 := by
  unfold W
  split
  · rename_i he
    subst g
    change RelativeSourceSections.graphSection s 0 (sourceFrame k i)=0
    rw [sourceFrame_support k i (by simpa [sliceGrade,mode] using Ne.symm h),map_zero]
  · split
    · rename_i he
      subst g
      change RelativeSourceSections.graphSection s 1 (sourceFrame k i)=0
      rw [sourceFrame_support k i (by simpa [sliceGrade,mode] using Ne.symm h),map_zero]
    · split
      · rename_i he
        subst g
        change RelativeSourceSections.graphSection s 0 (Hframe k i)=0
        rw [Hframe_support k i (by simpa [sliceGrade,mode] using Ne.symm h),map_zero]
      · split
        · rename_i he
          subst g
          change RelativeSourceSections.graphSection s 0 (reflectedFrame k i)=0
          rw [reflected_support k i (by simpa [sliceGrade,mode] using Ne.symm h),map_zero]
        · change C (RationalAnchor.W g k i)=0
          have hz : ∀ g : Fin 9, g≠1 → g≠2 → g≠3 → g≠4 →
              ∀ k : Fin 4, ∀ i : I, sliceGrade g i≠k.val/2 →
                RationalAnchor.W g k i=0 := by decide
          rw [hz g ‹_› ‹_› ‹_› ‹_› k i h,map_zero]

def Mixed (g : Fin 9) (e : Nat) (A : M Hull) : Prop :=
  ∀ i j, (rowGrade i+columnGrade g j)%2≠e → A i j=0

theorem combined_grade (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (t : I → M Hull) (ht : RelativePhysicalError.Graded t) (k : Fin 4) :
    Mixed g (k.val/2) (RelativePhysicalError.combine g (W s g) t k) := by
  intro i j h
  rw [RelativePhysicalError.combine,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : sliceGrade g l=k.val/2
  · have hz : RelativePhysicalError.permute g t l i j=0 := by
      unfold RelativePhysicalError.permute
      by_cases h0 : mode g=0
      · rw [if_pos h0]
        apply ht
        simpa [sliceGrade,columnGrade,rowGrade,h0,RelativePhysicalError.grade,hl] using h
      · rw [if_neg h0]
        by_cases h1 : mode g=1
        · rw [if_pos h1]
          apply ht
          simp [sliceGrade,columnGrade,rowGrade,h0,RelativePhysicalError.grade] at hl h ⊢
          omega
        · rw [if_neg h1]
          apply ht
          simp [sliceGrade,columnGrade,rowGrade,h0,RelativePhysicalError.grade] at hl h ⊢
          omega
    simp [Matrix.smul_apply,hz]
  · simp [Matrix.smul_apply,W_support s g k l hl]

def sign (p : I → Nat) : M Hull :=
  Matrix.diagonal (fun i => if p i=0 then 1 else -1)
def gamma := sign rowGrade
def delta (g : Fin 9) := sign (columnGrade g)

theorem mixed_intertwine (g : Fin 9) (k : Fin 4) (A : M Hull)
    (h : Mixed g (k.val/2) A) :
    gamma*A=(-1 : Hull)^(k.val/2) • (A*delta g) := by
  ext i j
  simp only [gamma,delta,sign,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul]
  by_cases he : (rowGrade i+columnGrade g j)%2=k.val/2
  · have hi : rowGrade i<2 := by have := i.isLt; unfold rowGrade; omega
    have hj : columnGrade g j<2 := by
      unfold columnGrade
      split
      · have := j.isLt; unfold rowGrade; omega
      · fin_cases j <;> decide
    have hk : k.val/2<2 := by omega
    interval_cases hr : rowGrade i <;>
      interval_cases hc : columnGrade g j <;>
      interval_cases hd : k.val/2 <;>
      simp_all
  · rw [h i j he,mul_zero,zero_mul,mul_zero]

theorem grade_intertwine (k : Fin 4) (A : M Hull)
    (h : gamma*A=(-1 : Hull)^(k.val/2) • (A*gamma)) :
    Graded (k.val/2) A := by
  intro i j hij
  have hh := congrFun (congrFun h i) j
  simp only [gamma,sign,rowGrade,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul] at hh
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num at hij hh ⊢ <;> try contradiction <;> linear_combination hh

theorem normalized_grade (g : Fin 9) (T N : Fin 4 → M Hull)
    (ht : ∀ k,Mixed g (k.val/2) (T k))
    (hu : IsUnit ((T 0).map emb)) (hn : ∀ k,N k*T 0=T k)
    (k : Fin 4) : Graded (k.val/2) (N k) := by
  apply grade_intertwine k
  have h0 := mixed_intertwine g 0 (T 0) (ht 0)
  have hk := mixed_intertwine g k (T k) (ht k)
  have h0' : gamma*T 0=T 0*delta g := by simpa using h0
  have h : (gamma*N k)*T 0=
      (((-1 : Hull)^(k.val/2)) • (N k*gamma))*T 0 := by
    calc
      _ = gamma*T k := by rw [Matrix.mul_assoc,hn]
      _ = (-1 : Hull)^(k.val/2) • (T k*delta g) := hk
      _ = _ := by rw [← hn k,Matrix.mul_assoc,← h0',← Matrix.mul_assoc,
        Matrix.smul_mul,Matrix.mul_assoc]
  have hm := congrArg (fun A : M Hull => A.map emb) h
  rw [Matrix.map_mul,Matrix.map_mul] at hm
  let v := hu.unit
  have hv : (v : M ActualAggregateCommutation.K)=(T 0).map emb := hu.unit_spec
  rw [← hv] at hm
  have hc := congrArg (fun A : M ActualAggregateCommutation.K =>
    A*(↑v⁻¹ : M ActualAggregateCommutation.K)) hm
  simp only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] at hc
  exact Spectral.TargetSpanDescent.injective_matrix emb
    (IsFractionRing.injective Hull ActualAggregateCommutation.K) hc

theorem pair_graded (l : Fin 2) : RelativePhysicalError.Graded (RelativeActualTensor.pair l) :=
  fun k => RelativeActualTensor.pair_grade (RelativeTarget.solution.comp C)
    (RelativeTarget.solution ∘ RelativeAugmentedChart.x) l k

theorem target_graded : RelativePhysicalError.Graded RelativeActualTensor.target := by
  intro k i j h
  simp [RelativeActualTensor.target,RelativeActualTensor.liftTotal_grade k i j h,subst_zero]

variable (P : PType) (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)

theorem F_grade (g : Fin 9) (k : Fin 4) :
    Graded (k.val/2) (ActualGroupData.F P hP s hs g k) :=
  normalized_grade g (rawR s g) _
    (fun k => combined_grade s g _ (pair_graded 0) k)
    (rawR_unit_field P hP s hs g) (R_ratio P hP s hs g) k

theorem G_grade (g : Fin 9) (k : Fin 4) :
    Graded (k.val/2) (ActualGroupData.G s g k) := by
  apply normalized_grade g (rawS s g) _
    (fun k => combined_grade s g _ (pair_graded 1) k)
    (mapped_unit _ (S_unit s g))
  intro j
  unfold ActualGroupData.G
  rw [← (S_unit s g).unit_spec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

theorem A_grade (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) (k : Fin 4) :
    Graded (k.val/2) (ActualGroupData.A s e he g k) :=
  normalized_grade g (targetY s g) _
    (fun k => combined_grade s g _ target_graded k)
    (mapped_unit _ (targetY_unit s g e he))
    (fun j => (ActualGroupData.A_binding s e he g j).symm) k

theorem B_grade (g : Fin 9) (k : Fin 4) :
    Graded (k.val/2) (ActualGroupData.B P hP s hs g k) :=
  graded_sub (F_grade P hP s hs g k) (G_grade s g k)

/-- Odd inverse in the actual hull. Use the unit identity itself
rather than specializing an inverse at a finite jet. -/
theorem odd_inv_grade (A : M Hull) (ha : Graded 1 A) (u : IsUnit A) :
    Graded 1 (↑u.unit⁻¹ : M Hull) := by
  have h : gamma*A= -(A*gamma) := by
    ext i j
    simp only [gamma,sign,rowGrade,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.neg_apply]
    by_cases hh : (i.val/4+j.val/4)%2=1
    · have hi := i.isLt
      have hj := j.isLt
      by_cases hi' : i.val/4=0 <;> by_cases hj' : j.val/4=0 <;>
        simp_all <;> omega
    · rw [ha i j hh,mul_zero,zero_mul,neg_zero]
  let B := (↑u.unit⁻¹ : M Hull)
  have hl : B*A=1 := by rw [← u.unit_spec,Units.inv_mul]
  have hr : A*B=1 := by rw [← u.unit_spec,Units.mul_inv]
  have hh : gamma*B= -(B*gamma) := by
    calc
      _ = B*A*gamma*B := by rw [hl,Matrix.one_mul]
      _ = B*(A*gamma)*B := by noncomm_ring
      _ = B*(-(gamma*A))*B := by rw [h,neg_neg]
      _ = -(B*gamma*(A*B)) := by noncomm_ring
      _ = _ := by rw [hr,Matrix.mul_one]
  exact grade_intertwine 2 B (by simpa using hh)

theorem X_grade (g : Fin 9) : Graded 1 (ActualGroupData.X P hP s hs g) := by
  exact graded_mul (B_grade P hP s hs g 1)
    (odd_inv_grade _ (B_grade P hP s hs g 2) (ActualGroupData.B_unit P hP s hs g))

theorem Z_grade (g : Fin 9) : Graded 0 (ActualGroupData.Z P hP s hs g) := by
  exact graded_mul (B_grade P hP s hs g 3)
    (odd_inv_grade _ (B_grade P hP s hs g 2) (ActualGroupData.B_unit P hP s hs g))

end
end Brent.Paper2.Residual.ActualGroupGrading
