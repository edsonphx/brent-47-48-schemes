import Brent.Paper2.Nonlinear.GenericCrossRank128

/-! Independent Agent 45 audit of the C195-F restricted cross minor.
The increasing retained columns are 16..95 and 112..159. Independent
Gaussian elimination over ZMod 1013 on the actual rational inputs
gave determinant residues 996 and 674. These receipts are documentary:
the source below instead checks the two restricted left inverses.
The padded 160-square inverse is not used by restricted_kernel. -/
namespace Brent.Paper2.Nonlinear.Agent45ExactAuditRestrictedCross
open scoped BigOperators
open MvPolynomial CrossPolynomialOperator
open Agent30OddRankSource
open GenericCrossRank128 (axisColumn selected witness coords rowIndex point row80 polyRow80)
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

def retained (i : Fin 128) : Fin 160 :=
  ⟨if i.val < 80 then i.val + 16 else i.val + 32, by
    have h := i.isLt
    split <;> omega⟩

def splitColumn (j : Fin 160) : Fin 128 ⊕ Fin 32 :=
  if h : j.val < 16 then
    .inr ⟨j.val, by omega⟩
  else if h' : j.val < 96 then
    .inl ⟨j.val - 16, by omega⟩
  else if h'' : j.val < 112 then
    .inr ⟨j.val - 80, by omega⟩
  else
    .inl ⟨j.val - 32, by have hj := j.isLt; omega⟩

theorem partition_left : Function.LeftInverse splitColumn
    (Sum.elim retained axisColumn) := by decide

theorem partition_right : Function.RightInverse splitColumn
    (Sum.elim retained axisColumn) := by decide

def partition : (Fin 128 ⊕ Fin 32) ≃ Fin 160 :=
  ⟨Sum.elim retained axisColumn, splitColumn, partition_left, partition_right⟩

theorem selected_injective : Function.Injective selected := by decide

def restrictedMinor (g : Fin 2) : OddRuling.M 128 :=
  OddRuling.cache fun i k =>
    row80 witness g (coords ⟨i.val, by omega⟩).1
      (coords ⟨i.val, by omega⟩).2
      (rowIndex ⟨i.val, by omega⟩) (retained k)

def restrictedInverse (g : Fin 2) : OddRuling.M 128 :=
  OddRuling.inv (restrictedMinor g)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem restricted_inverse_entries : ∀ g : Fin 2, ∀ i j : Fin 128,
    (restrictedInverse g * restrictedMinor g) i j =
      (1 : OddRuling.M 128) i j := by decide

theorem restricted_det_ne (g : Fin 2) : (restrictedMinor g).det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det (Matrix.ext (restricted_inverse_entries g))
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h
  exact zero_ne_one h

theorem restricted_entry (g : Fin 2) (i k : Fin 128) :
    restrictedMinor g i k =
      row80 witness g (coords ⟨i.val, by omega⟩).1
        (coords ⟨i.val, by omega⟩).2
        (rowIndex ⟨i.val, by omega⟩) (retained k) := by
  unfold restrictedMinor
  rw [Agent30OddRankWitness.cache_eq]

/-- Direct residue kernel: first eliminate the exact axis coordinates,
then apply the true 128-square minor. No padded inverse is consumed. -/
theorem residue_kernel (g : Fin 2) (w : Fin 160 → E)
    (hw : ∀ i : Fin 160,
      (∑ k : Fin 160, row80 witness g (coords i).1 (coords i).2
        (rowIndex i) k * w k) = 0) : w = 0 := by
  have ha (i : Fin 32) : w (axisColumn i) = 0 := by
    let j : Fin 160 := ⟨128+i.val, by have hi := i.isLt; omega⟩
    have hj0 : ¬j.val < 128 := by dsimp [j]; omega
    have hj : rowIndex j = ⟨48+i.val, by have hi := i.isLt; omega⟩ := by
      apply Fin.ext
      unfold rowIndex
      simp only [dif_neg hj0]
      change 48+(128+i.val)-128=48+i.val
      omega
    have hrow (k : Fin 160) :
        row80 witness g (coords j).1 (coords j).2 (rowIndex j) k =
          (if k=axisColumn i then 1 else 0) := by
      rw [hj]
      unfold row80
      have hn : ¬(48+i.val)<48 := by omega
      simp only [dif_neg hn]
      have hidx : (⟨48+i.val-48, by have hi := i.isLt; omega⟩ : Fin 32)=i := by
        apply Fin.ext
        omega
      rw [hidx]
    have h := hw j
    simp only [hrow, ite_mul, one_mul, zero_mul] at h
    rw [Finset.sum_eq_single (axisColumn i)] at h
    · simpa using h
    · intro k _ hk
      simp [hk]
    · simp
  have hr : (restrictedMinor g).mulVec (fun k => w (retained k)) = 0 := by
    funext i
    let j : Fin 160 := ⟨i.val, by omega⟩
    let f : Fin 160 → E := fun k =>
      row80 witness g (coords j).1 (coords j).2 (rowIndex j) k * w k
    have hsum : (∑ k : Fin 160, f k) = 0 := hw j
    have hp : (∑ k : Fin 128 ⊕ Fin 32, f (partition k)) = 0 := by
      rw [Equiv.sum_comp partition f]
      exact hsum
    rw [Fintype.sum_sum_type] at hp
    have haxis : (∑ k : Fin 32, f (partition (.inr k))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      change row80 witness g (coords j).1 (coords j).2 (rowIndex j)
        (axisColumn k) * w (axisColumn k) = 0
      rw [ha, mul_zero]
    rw [haxis, add_zero] at hp
    change (∑ k : Fin 128, restrictedMinor g i k * w (retained k)) = 0
    change (∑ k : Fin 128,
      row80 witness g (coords j).1 (coords j).2 (rowIndex j)
        (retained k) * w (retained k)) = 0 at hp
    simpa only [restricted_entry, j] using hp
  have hz := Closure.mulVec_zero_of_unit_det (restrictedMinor g)
    (Ne.isUnit (restricted_det_ne g)) _ hr
  funext j
  obtain ⟨k, rfl⟩ := partition.surjective j
  cases k with
  | inl k => exact congrFun hz k
  | inr k => exact ha k

/-- The characteristic-zero kernel is proved from the independently
restricted residue minor and the exact coefficient-rank transfer.
This does not call GenericCrossRank128.kernel or its inverse_entries. -/
theorem restricted_kernel {R L : Type*} [CommRing R] [Field L]
    (s : R →+* E) (j : R →+* L) (hj : Function.Injective j)
    (a : Data R) (g : Fin 2) (ha : a.map s = witness)
    (v : Fin 160 → L)
    (hv : ∀ i, MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160, v k • MvPolynomial.map j (polyRow80 a g i k)) :
    v = 0 := by
  apply PolynomialRankTransfer.kernel_mod_equation s j hj (polyRow80 a g)
    (polyCubic a) _ rowIndex point _ _ v hv
  · intro hz
    have h := congrArg (eval (![1,0] : Fin 2 → E)) hz
    rw [eval_polyCubic, ha, map_zero] at h
    exact GenericCrossRank128.cubic_nonzero h
  · intro i
    unfold point
    rw [eval_polyCubic, ha]
    exact GenericCrossRank128.witness_points i
  · intro w hw
    apply residue_kernel g w
    intro i
    have h := hw i
    simpa only [point, GenericCrossRank128.eval_row80, ha] using h

end Brent.Paper2.Nonlinear.Agent45ExactAuditRestrictedCross
