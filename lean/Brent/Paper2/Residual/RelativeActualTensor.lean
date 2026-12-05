import Brent.Paper2.Residual.RelativePhysicalError

/-! Bind the shared error tensor to the actual polynomial pair
and to the full varying common target, including the entries
outside the packed 256-coordinate grading. -/
namespace Brent.Paper2.Residual.RelativeActualTensor
open scoped BigOperators
open MvPowerSeries
open RationalAnchor (I parity)
open RelativePhysicalError
open RelativePivotHull (Hull)
open Nonlinear

section Grading
variable {R : Type*} [CommRing R]

def Homogeneous (e : Nat) (A : Matrix I I R) : Prop :=
  ∀ i j, grade i j≠e → A i j=0

theorem grade_chain : ∀ i j k : I,
    grade i k=(grade i j+grade j k)%2 := by decide

theorem grade_diag : ∀ i : I, grade i i=0 := by decide

theorem grade_mul {e f : Nat} {A B : Matrix I I R}
    (ha : Homogeneous e A) (hb : Homogeneous f B) :
    Homogeneous ((e+f)%2) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h1 : grade i l=e
  · have h2 : grade l j≠f := by
      intro hh
      exact h (by rw [grade_chain i l j,h1,hh])
    rw [hb l j h2,mul_zero]
  · rw [ha i l h1,zero_mul]

theorem grade_one : Homogeneous 0 (1 : Matrix I I R) := by
  intro i j h
  by_cases hij : i=j
  · subst j
    exact (h (grade_diag i)).elim
  · simp [Matrix.one_apply,hij]

theorem grade_pow {A : Matrix I I R} (ha : Homogeneous 1 A) (n : Nat) :
    Homogeneous (n%2) (A^n) := by
  induction n with
  | zero => simpa using (grade_one (R:=R))
  | succ n ih =>
    rw [pow_succ]
    have hh := grade_mul ih ha
    rwa [show (n%2+1)%2=(n+1)%2 by omega] at hh

theorem grade_add {e : Nat} {A B : Matrix I I R}
    (ha : Homogeneous e A) (hb : Homogeneous e B) :
    Homogeneous e (A+B) := by
  intro i j h
  simp [Matrix.add_apply,ha i j h,hb i j h]

theorem grade_smul {e : Nat} {A : Matrix I I R}
    (ha : Homogeneous e A) (c : R) : Homogeneous e (c • A) := by
  intro i j h
  simp [Matrix.smul_apply,ha i j h]

theorem grade_sum {ι : Type*} [Fintype ι] {e : Nat}
    {A : ι → Matrix I I R} (ha : ∀ l, Homogeneous e (A l)) :
    Homogeneous e (∑ l,A l) := by
  intro i j h
  simp [Matrix.sum_apply,ha _ i j h]

theorem grade_elementary (e : Fin 2) (l : Fin 32) :
    Homogeneous e.val (Spectral.TransferJacobian.elementary e.val l : Matrix I I R) := by
  have hgrade : ∀ (f : Fin 2) (k : Fin 32),
      grade (Spectral.TransferJacobian.row k)
        (Spectral.TransferJacobian.col f.val k)=f.val := by decide
  intro i j h
  unfold Spectral.TransferJacobian.elementary
  apply if_neg
  rintro ⟨hi,hj⟩
  exact h (by rw [hi,hj,hgrade])

end Grading

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem anchor_ref_grade : ∀ (g : Fin 2) (i j : I),
    grade i j≠0 → RationalAnchor.ref g i j=0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem anchor_gen_grade : ∀ (g : Fin 2) (i j : I),
    grade i j≠1 → RationalAnchor.gen g i j=0 := by decide +kernel

section Pair
variable {R : Type*} [CommRing R]

theorem ref_grade (f : Rat →+* R) (x : Fin 176 → R) (g : Fin 2) :
    Homogeneous 0 (RelativePairChart.ref f x g) := by
  unfold RelativePairChart.ref
  apply grade_add
  · intro i j h
    change f (RationalAnchor.ref g i j)=0
    rw [anchor_ref_grade g i j h,map_zero]
  · apply grade_sum
    intro l
    exact grade_smul (grade_elementary (R:=R) 0 l) _

theorem gen_grade (f : Rat →+* R) (x : Fin 176 → R) (g : Fin 2) :
    Homogeneous 1 (RelativePairChart.gen f x g) := by
  unfold RelativePairChart.gen
  apply grade_add
  · intro i j h
    change f (RationalAnchor.gen g i j)=0
    rw [anchor_gen_grade g i j h,map_zero]
  · apply grade_sum
    intro l
    exact grade_smul (grade_elementary (R:=R) 1 l) _

theorem pair_grade (f : Rat →+* R) (x : Fin 176 → R) (g : Fin 2) (k : I) :
    Homogeneous (parity k) (RelativePairChart.pair f x g k) := by
  unfold RelativePairChart.pair
  apply grade_sum
  intro l
  apply grade_smul
  have hh := grade_mul (grade_pow (gen_grade f x g) (2*l.val+parity k))
    (ref_grade f x g)
  have hp : parity k<2 := by fin_cases k <;> decide
  rwa [show ((2*l.val+parity k)%2+0)%2=parity k by omega] at hh

end Pair

theorem field_total_grade (k : I) (i j : I) (hg : grade i j≠parity k) :
    RelativeTarget.totalField k i j=0 := by
  have h (l : I) (hl : grade i j≠parity l) :
      Receiving.total RelativeTarget.source l i j=0 := by
    have hp : (Fin.ofNat 4 l.val).val/2=parity l := by fin_cases l <;> decide
    have hv : grade i j≠(Fin.ofNat 4 l.val).val/2 := by rwa [hp]
    unfold Receiving.total
    split
    · simp [PhysicalSource.D,PhysicalSource.graded,grade] at hv ⊢
      simp [hv]
    · rw [Receiving.shiftInPhysical,Receiving.cache_eq]
      simp only [Receiving.mix2,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      apply Finset.sum_eq_zero
      intro m _
      have hm : (Fin.ofNat 4 (2*((Fin.ofNat 4 l.val).val/2)+m.val)).val/2=
          (Fin.ofNat 4 l.val).val/2 := by
        fin_cases l <;> fin_cases m <;> decide
      have hz : grade i j≠
          (Fin.ofNat 4 (2*((Fin.ofNat 4 l.val).val/2)+m.val)).val/2 := by rwa [hm]
      simp [OriginalTotal.shiftFromPhysical,PhysicalSource.graded,grade] at hz ⊢
      simp [hz]
  unfold RelativeTarget.totalField Receiving.sliceChange
  split
  · rename_i hk
    subst k
    have h7 : grade i j≠parity (7 : I) := by exact hg
    simp [Matrix.add_apply,Matrix.smul_apply,h 6 hg,h 7 h7]
  · exact h k hg

theorem liftTotal_grade (k i j : I) (h : grade i j≠parity k) :
    RelativeTarget.liftTotal k i j=0 := by
  apply RelativeTarget.ctx.inj
  rw [RelativeTarget.liftTotal_emb,map_zero]
  exact field_total_grade k i j h

noncomputable def pair (g : Fin 2) (k : I) : Matrix I I Hull :=
  RelativePairChart.pair (RelativeTarget.solution.comp C)
    (RelativeTarget.solution ∘ RelativeAugmentedChart.x) g k

noncomputable def target (k : I) : Matrix I I Hull :=
  fun i j => RelativeTarget.solution
    (subst RelativeTarget.baseIn (RelativeTarget.liftTotal k i j))

noncomputable def difference (k : I) : Matrix I I Hull :=
  pair 0 k+pair 1 k-target k

theorem difference_graded : Graded difference := by
  intro k i j h
  have h0 := pair_grade (RelativeTarget.solution.comp C)
    (RelativeTarget.solution ∘ RelativeAugmentedChart.x) 0 k i j h
  have h1 := pair_grade (RelativeTarget.solution.comp C)
    (RelativeTarget.solution ∘ RelativeAugmentedChart.x) 1 k i j h
  simp [difference,pair,Matrix.add_apply,Matrix.sub_apply,h0,h1,target,
    liftTotal_grade k i j h,subst_zero]

theorem difference_packed (i : Fin 256) :
    packed difference i=packedResidual i := by
  unfold packed difference packedResidual
  rw [map_sub]
  unfold RelativeAugmentedChart.total
  rw [RelativePairChart.map_total]
  rfl

/-- This is the shared 84-error tensor on the actual ten-variable
pair, with the full original receiving target; no grading premise
is left in the contraction identity. -/
theorem actual_pullback (e : Fin 84 → Hull)
    (he : ∀ j, RelativeDivisor.residual j=parameter*e j)
    (g : Fin 9) (W : Matrix (Fin 4) I Hull) (k : Fin 4) :
    combine g W difference k=
      parameter • PhysicalGroupPullback.errorMap g W k e :=
  physical_pullback difference difference_graded difference_packed e he g W k

/-- Exact full-tensor closure, including the coordinates that are
not stored in the packed residual vector. -/
theorem total_of_residual_zero (h : RelativeDivisor.residual=0) :
    ∀ k : I, pair 0 k+pair 1 k=target k := by
  have hz : ∀ j : Fin 84, RelativeDivisor.residual j =
      parameter*(0 : Fin 84 → Hull) j := by
    intro j
    rw [h]
    simp
  have hd := tensor_identity difference difference_graded difference_packed
    (0 : Fin 84 → Hull) hz
  intro k
  apply sub_eq_zero.mp
  change difference k=0
  rw [hd]
  simp [omittedTensor]

end Brent.Paper2.Residual.RelativeActualTensor
