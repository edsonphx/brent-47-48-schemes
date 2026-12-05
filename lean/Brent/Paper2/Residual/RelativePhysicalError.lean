import Brent.Paper2.Residual.RelativeParameter
import Brent.Paper2.Residual.PhysicalGroupPullback

/-! The 84 entries in the coefficient operator really are the
omitted entries of the common physical total. The following
identities are over the completed hull, not a residue field.
Only finite index and support checks use decidability. -/
namespace Brent.Paper2.Residual.RelativePhysicalError
open scoped BigOperators
open MvPowerSeries
open RationalAnchor (I parity mode)
open Spectral.TransferJacobian (row col elementary)
open RelativePivotHull (Hull)
open RelativeAugmentedChart (total)
open RelativeParameter (parameter)
open PhysicalGroupPullback (M errorBasis permutedBasis combinedBasis errorMap)

def slice (i : Fin 256) : I := Fin.ofNat 8 (i.val/32)
def slot (i : Fin 256) : Fin 32 := Fin.ofNat 32 i.val

def pack (k i j : I) : Fin 256 :=
  ⟨32*k.val+4*i.val+j.val%4,by
    have hk := k.isLt
    have hi := i.isLt
    omega⟩

def grade (i j : I) : Nat := (i.val/4+j.val/4)%2

def Graded (t : I → M Hull) : Prop :=
  ∀ k i j, grade i j≠parity k → t k i j=0

def packed (t : I → M Hull) (i : Fin 256) : Hull :=
  t (slice i) (row (slot i)) (col (parity (slice i)) (slot i))

set_option maxHeartbeats 0 in
theorem packed_support : ∀ (i : Fin 256) (j : Fin 84),
    (slice i=slice (ActualAnchor.omitted j) ∧
      (row (slot i)=row (slot (ActualAnchor.omitted j)) ∧
       col (parity (slice i)) (slot i)=
        col (parity (slice (ActualAnchor.omitted j))) (slot (ActualAnchor.omitted j)))) ↔
      i=ActualAnchor.omitted j := by decide +kernel

theorem pack_correct : ∀ k i j : I, grade i j=parity k →
    slice (pack k i j)=k ∧ row (slot (pack k i j))=i ∧
      col (parity (slice (pack k i j))) (slot (pack k i j))=j := by decide

theorem packed_grade : ∀ i : Fin 256,
    grade (row (slot i)) (col (parity (slice i)) (slot i))=parity (slice i) := by decide

theorem omitted_injective : Function.Injective ActualAnchor.omitted := by decide

theorem packed_injective {a b : I → M Hull}
    (ha : Graded a) (hb : Graded b) (h : ∀ i, packed a i=packed b i) :
    a=b := by
  funext k
  ext i j
  by_cases hg : grade i j=parity k
  · obtain ⟨hs,hr,hc⟩ := pack_correct k i j hg
    have hp := h (pack k i j)
    simpa only [packed,hs,hr,hc] using hp
  · rw [ha k i j hg,hb k i j hg]

theorem errorBasis_packed (j : Fin 84) (i : Fin 256) :
    packed (errorBasis (R:=Hull) j) i=
      if i=ActualAnchor.omitted j then 1 else 0 := by
  change (if slice i=slice (ActualAnchor.omitted j) then
      elementary (parity (slice (ActualAnchor.omitted j)))
        (slot (ActualAnchor.omitted j)) else (0 : M Hull))
    (row (slot i)) (col (parity (slice i)) (slot i))=_
  by_cases hs : slice i=slice (ActualAnchor.omitted j)
  · rw [if_pos hs]
    unfold elementary
    have he := packed_support i j
    rw [show (row (slot i)=row (slot (ActualAnchor.omitted j)) ∧
      col (parity (slice i)) (slot i)=
        col (parity (slice (ActualAnchor.omitted j))) (slot (ActualAnchor.omitted j))) ↔
      i=ActualAnchor.omitted j from by simpa only [hs,true_and] using he]
  · rw [if_neg hs,Matrix.zero_apply,if_neg]
    intro he
    exact hs (congrArg slice he)

theorem errorBasis_graded (j : Fin 84) : Graded (errorBasis (R:=Hull) j) := by
  intro k i l hg
  change (if k=slice (ActualAnchor.omitted j) then
    elementary (parity (slice (ActualAnchor.omitted j)))
      (slot (ActualAnchor.omitted j)) else (0 : M Hull)) i l=0
  by_cases hs : k=slice (ActualAnchor.omitted j)
  · rw [if_pos hs]
    unfold elementary
    by_cases he : i=row (slot (ActualAnchor.omitted j)) ∧
      l=col (parity (slice (ActualAnchor.omitted j))) (slot (ActualAnchor.omitted j))
    · exfalso
      apply hg
      rw [he.1,he.2,hs]
      exact packed_grade _
    · rw [if_neg he]
  · rw [if_neg hs,Matrix.zero_apply]

noncomputable def omittedTensor (e : Fin 84 → Hull) (k : I) : M Hull :=
  ∑ j : Fin 84, e j • errorBasis j k

theorem omittedTensor_graded (e : Fin 84 → Hull) :
    Graded (omittedTensor e) := by
  intro k i j h
  simp only [omittedTensor,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,errorBasis_graded _ _ _ _ h,mul_zero,Finset.sum_const_zero]

theorem omittedTensor_packed (e : Fin 84 → Hull) (i : Fin 256) :
    packed (omittedTensor e) i=∑ j : Fin 84,
      if i=ActualAnchor.omitted j then e j else 0 := by
  change (∑ j : Fin 84, e j • errorBasis j (slice i))
      (row (slot i)) (col (parity (slice i)) (slot i))=_
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change e j*packed (errorBasis j) i=_
  rw [errorBasis_packed,mul_ite,mul_one,mul_zero]

noncomputable def packedResidual (i : Fin 256) : Hull :=
  RelativeTarget.solution (total i-RelativeTarget.target i)

/-- Every packed total difference is exactly the corresponding
entry of the single omitted tensor, with the normalized h factor. -/
theorem residual_packed (e : Fin 84 → Hull)
    (he : ∀ j, RelativeDivisor.residual j=parameter*e j) (i : Fin 256) :
    packedResidual i=parameter*packed (omittedTensor e) i := by
  rw [omittedTensor_packed]
  by_cases ho : ∃ j, ActualAnchor.omitted j=i
  · obtain ⟨j,rfl⟩ := ho
    rw [Finset.sum_eq_single j]
    · simp only [if_pos rfl]
      exact he j
    · intro l _ hlj
      rw [if_neg]
      intro h
      exact hlj (omitted_injective h.symm)
    · simp
  · obtain ⟨j,rfl⟩ := (ActualAnchor.partition i).mpr ho
    have hz : ∀ l : Fin 84, ActualAnchor.selected j≠ActualAnchor.omitted l :=
      fun l hh => ho ⟨l,hh.symm⟩
    simp only [hz,if_false,Finset.sum_const_zero,mul_zero]
    exact RelativeTarget.solution_pivots j

/-- Upgrade the packed identity to the entire physical tensor,
using the actual split grading. No omitted entries outside the
selected 256 coordinates can be hidden in this step. -/
theorem tensor_identity (t : I → M Hull) (ht : Graded t)
    (hp : ∀ i, packed t i=packedResidual i)
    (e : Fin 84 → Hull)
    (he : ∀ j, RelativeDivisor.residual j=parameter*e j) :
    t=fun k => parameter • omittedTensor e k := by
  apply packed_injective ht
  · intro k i j hg
    simp [Matrix.smul_apply,omittedTensor_graded e k i j hg]
  · intro i
    rw [hp,residual_packed e he]
    rfl

def permute (g : Fin 9) (t : I → M Hull) (k : I) : M Hull :=
  fun i j => if mode g=0 then t k i j
    else if mode g=1 then t j k i else t j i k

def combine (g : Fin 9) (W : Matrix (Fin 4) I Hull)
    (t : I → M Hull) (k : Fin 4) : M Hull :=
  ∑ l : I, W k l • permute g t l

theorem permute_error (g : Fin 9) (e : Fin 84 → Hull) (l : I) :
    permute g (fun k => parameter • omittedTensor e k) l=
      ∑ j : Fin 84, (parameter*e j) • permutedBasis g j l := by
  ext i k
  by_cases h0 : mode g=0 <;> by_cases h1 : mode g=1 <;>
    simp [permute,omittedTensor,permutedBasis,h0,h1,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

/-- The same omitted tensor is permuted and contracted with each of
the nine physical moving frames. This gives precisely errorMap,
including arbitrary higher-order terms in the frame. -/
theorem combine_error (g : Fin 9) (W : Matrix (Fin 4) I Hull)
    (e : Fin 84 → Hull) (k : Fin 4) :
    combine g W (fun l => parameter • omittedTensor e l) k=
      parameter • errorMap g W k e := by
  unfold combine
  simp_rw [permute_error,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  change (∑ j : Fin 84, ∑ l : I,
      (W k l*(parameter*e j)) • permutedBasis g j l)=
      parameter • (∑ j : Fin 84, e j • combinedBasis g W j k)
  simp only [combinedBasis,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  ring

theorem physical_pullback (t : I → M Hull) (ht : Graded t)
    (hp : ∀ i, packed t i=packedResidual i)
    (e : Fin 84 → Hull)
    (he : ∀ j, RelativeDivisor.residual j=parameter*e j)
    (g : Fin 9) (W : Matrix (Fin 4) I Hull) (k : Fin 4) :
    combine g W t k=parameter • errorMap g W k e := by
  rw [tensor_identity t ht hp e he,combine_error]

end Brent.Paper2.Residual.RelativePhysicalError
