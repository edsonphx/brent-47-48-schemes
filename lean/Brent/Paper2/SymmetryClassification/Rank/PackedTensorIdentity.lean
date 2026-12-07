import Brent.Paper2.SymmetryClassification.Rank.PackedProduct

/-! Exact verification of the original 4-by-4 multiplication tensor.
A single signed-radix equality per presentation replaces 4096 separate
tensor-coordinate decisions. The existing Jacobian digit bounds are
reused, and all 4096 coefficients are recovered by packCube_zero. -/
namespace Brent.Paper2.SymmetryClassification.Rank.PackedTensorIdentity

open Brent
open PackedProduct
open scoped BigOperators

/-- One tensor product for each of the original 48 ordered summands. -/
def packedPointTensor (B : Int) (p : PInt) : Int :=
  ∑ s : Term48, packMode B .u (p.u s) *
    packMode B .v (p.v s) * packMode B .w (p.w s)

theorem packedPointTensor_eq (B : Int) (p : PInt) :
    packCube B (fun a b c => p.entry (axisEntry a) (axisEntry b) (axisEntry c)) =
      packedPointTensor B p := by
  simp only [Decomposition.entry, packCube_sum, packedPointTensor]
  apply Finset.sum_congr rfl
  intro s _
  rw [packCube_product] <;> rfl

theorem packCube_scale (B t : Int) (f : Axis → Axis → Axis → Int) :
    packCube B (fun a b c => t * f a b c) = t * packCube B f := by
  simp only [packCube, signedPack_scale]

def radix : Int := 2^32

/-- The matrix multiplication tensor has exactly the 64 nonzero
coordinates (i,j),(j,k),(i,k), in the same axis order as packMode. -/
def packedStandard : Int :=
  ∑ i : Vertex, ∑ j : Vertex, ∑ k : Vertex,
    radix ^ (256 * (axisEntry.symm (i,j)).val +
      16 * (axisEntry.symm (j,k)).val + (axisEntry.symm (i,k)).val)

set_option Elab.async false in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Shared, independently checkable identification of the sparse
standard tensor, independent of any submitted decomposition. -/
theorem packedStandard_eq :
    packCube radix (fun a b c =>
      matrixMultiplicationEntry Int (axisEntry a) (axisEntry b) (axisEntry c)) =
      packedStandard := by
  decide +kernel

theorem entry_bound (A : Int) (p : PInt) (hA : 0 ≤ A)
    (hp : PointBound A p) (a b c : MatEntry) :
    |p.entry a b c| ≤ 48 * (A*A*A) := by
  unfold Decomposition.entry
  calc
    |∑ s : Term48, p.u s a * p.v s b * p.w s c| ≤
        ∑ s : Term48, |p.u s a * p.v s b * p.w s c| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Term48, A*A*A := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul, abs_mul]
      exact mul_le_mul
        (mul_le_mul (hp s a).1 (hp s b).2.1 (abs_nonneg _) hA)
        (hp s c).2.2 (abs_nonneg _) (mul_nonneg hA hA)
    _ = 48 * (A*A*A) := by simp [nsmul_eq_mul]

theorem standard_bound (t : Int) (a b c : MatEntry) :
    |t * matrixMultiplicationEntry Int a b c| ≤ |t| := by
  unfold matrixMultiplicationEntry
  split <;> simp

theorem difference_bound (A t : Int) (p : PInt) (hA : 0 ≤ A)
    (hp : PointBound A p) (a b c : MatEntry) :
    |p.entry a b c - t * matrixMultiplicationEntry Int a b c| ≤
      48 * (A*A*A) + |t| := by
  calc
    _ = |p.entry a b c + -(t * matrixMultiplicationEntry Int a b c)| := by
      rw [sub_eq_add_neg]
    _ ≤ |p.entry a b c| + |-(t * matrixMultiplicationEntry Int a b c)| :=
      abs_add_le _ _
    _ = |p.entry a b c| + |t * matrixMultiplicationEntry Int a b c| := by
      rw [abs_neg]
    _ ≤ _ := add_le_add (entry_bound A p hA hp a b c) (standard_bound t a b c)

/-- The exact equality of packed tensors implies the original entrywise
identity. In particular no modular vanishing or sampled entry is used. -/
theorem tensor_exact_of_packed (A t : Int) (p : PInt)
    (hA : 0 ≤ A) (hp : PointBound A p)
    (hB : 48 * (A*A*A) + |t| < radix)
    (hz : packedPointTensor radix p = t * packedStandard)
    (a b c : MatEntry) :
    p.entry a b c = t * matrixMultiplicationEntry Int a b c := by
  let f : Axis → Axis → Axis → Int := fun i j k =>
    p.entry (axisEntry i) (axisEntry j) (axisEntry k) -
      t * matrixMultiplicationEntry Int (axisEntry i) (axisEntry j) (axisEntry k)
  have hf (i j k : Axis) : |f i j k| < radix :=
    lt_of_le_of_lt (difference_bound A t p hA hp _ _ _) hB
  have hpack : packCube radix f = 0 := by
    have he : f = fun i j k =>
        p.entry (axisEntry i) (axisEntry j) (axisEntry k) +
          (-t) * matrixMultiplicationEntry Int (axisEntry i) (axisEntry j) (axisEntry k) := by
      funext i j k
      dsimp only [f]
      ring
    rw [he, packCube_add, packedPointTensor_eq, packCube_scale,
      packedStandard_eq, hz]
    ring
  have h := packCube_zero radix (by norm_num [radix]) f hf hpack
    (axisEntry.symm a) (axisEntry.symm b) (axisEntry.symm c)
  apply sub_eq_zero.mp
  simpa only [f, Equiv.apply_symm_apply] using h

end Brent.Paper2.SymmetryClassification.Rank.PackedTensorIdentity

#print axioms Brent.Paper2.SymmetryClassification.Rank.PackedTensorIdentity.packedStandard_eq
#print axioms Brent.Paper2.SymmetryClassification.Rank.PackedTensorIdentity.tensor_exact_of_packed
