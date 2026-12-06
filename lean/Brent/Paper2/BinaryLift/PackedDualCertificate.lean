import Brent.Paper2.BinaryLift.DualCertificate
import Brent.Paper2.PackedBinaryRightInverse

/-! Packed dual Jacobian verification. Each word checks all sixteen variable
coordinates of one summand/mode. Literal factor and slice tables are only
used after their source equalities have been checked by Lean. The original
dualCheck, dualFunctional, residualCheck and public obstruction statements
are unchanged. -/
namespace Brent.Paper2.BinaryLift.Packed
open Brent.PackedRank Brent.PackedRank.RightInverse
open scoped BigOperators

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def entryNumber : MatEntry ≃ Fin 16 := finProdFinEquiv

private def pairNumber : MatEntry × MatEntry ≃ Fin 256 :=
  (Equiv.prodCongr entryNumber entryNumber).trans finProdFinEquiv

private def place (m : Mode) (a : MatEntry) (bc : MatEntry × MatEntry) :
    EquationIndex Vertex :=
  match m with
  | .u => (a, bc.1, bc.2)
  | .v => (bc.1, a, bc.2)
  | .w => (bc.1, bc.2, a)

private def pairCoeff (d : Decomposition Int Vertex Term47)
    (s : Term47) (m : Mode) (bc : MatEntry × MatEntry) : Int :=
  match m with
  | .u => d.v s bc.1 * d.w s bc.2
  | .v => d.u s bc.1 * d.w s bc.2
  | .w => d.u s bc.1 * d.v s bc.2

private def pairInput (d : Decomposition Int Vertex Term47)
    (s : Term47) (m : Mode) : SparseRow.Row :=
  SparseRow.ofIndexed (fun j : Fin 256 =>
    (j.val, pairCoeff d s m (pairNumber.symm j)))

private theorem original_eq_indexed (p : BinaryPoint) (s : Term47)
    (m : Mode) (a : MatEntry) :
    binaryOriginal p (variableNumber 47 (s,m,a)) =
      SparseRow.ofIndexed (fun j : Fin 256 =>
        ((equationNumber (place m a (pairNumber.symm j))).val,
          pairCoeff (binaryInt p) s m (pairNumber.symm j))) := by
  unfold binaryOriginal
  rw [Equiv.symm_apply_apply]
  cases m <;> rfl

def pack16 (f : Fin 16 → Bool) : Nat :=
  (if f 0 then 2^0 else 0) ^^^
  (if f 1 then 2^1 else 0) ^^^
  (if f 2 then 2^2 else 0) ^^^
  (if f 3 then 2^3 else 0) ^^^
  (if f 4 then 2^4 else 0) ^^^
  (if f 5 then 2^5 else 0) ^^^
  (if f 6 then 2^6 else 0) ^^^
  (if f 7 then 2^7 else 0) ^^^
  (if f 8 then 2^8 else 0) ^^^
  (if f 9 then 2^9 else 0) ^^^
  (if f 10 then 2^10 else 0) ^^^
  (if f 11 then 2^11 else 0) ^^^
  (if f 12 then 2^12 else 0) ^^^
  (if f 13 then 2^13 else 0) ^^^
  (if f 14 then 2^14 else 0) ^^^
  (if f 15 then 2^15 else 0)

private theorem bit_basis (b : Bool) (i j : Nat) :
    (if b then 2^i else 0).testBit j = (b && decide (i = j)) := by
  cases b <;> simp [Nat.testBit_two_pow, eq_comm]

theorem pack16_bit (f : Fin 16 → Bool) (a : Fin 16) :
    (pack16 f).testBit a.val = f a := by
  fin_cases a <;> simp [pack16, Nat.testBit_xor, bit_basis]

def packedSlice (mask : Nat) (m : Mode) (j : Fin 256) : Row :=
  ⟨pack16 (fun a => mask.testBit
      (equationNumber (place m (entryNumber.symm a) (pairNumber.symm j))).val), 0⟩

private theorem packedSlice_valid (mask : Nat) (m : Mode) (j : Fin 256) :
    (packedSlice mask m j).Valid := by
  simp [packedSlice, Row.Valid]

private theorem packedSlice_value (mask : Nat) (m : Mode) (j : Fin 256)
    (a : MatEntry) :
    value 2 (packedSlice mask m j) (entryNumber a).val =
      value 2 (dualRow mask (equationNumber (place m a (pairNumber.symm j)))) 0 := by
  have hb := pack16_bit
    (fun k => mask.testBit
      (equationNumber (place m (entryNumber.symm k) (pairNumber.symm j))).val)
    (entryNumber a)
  simp only [Equiv.symm_apply_apply] at hb
  cases he : mask.testBit (equationNumber (place m a (pairNumber.symm j))).val <;>
    simp [packedSlice, dualRow, value, bitVal, hb, he]

/-- Reindex the packed sparse sum over the original generating entries,
including duplicate coordinates, zero coefficients and out-of-range entries. -/
private theorem indexed_value {n w : Nat} (B : Fin w → Row)
    (hB : ∀ j, (B j).Valid) (f : Fin n → Nat × Int) (k : Nat) :
    value 2 (applySparse 2 B (SparseRow.ofIndexed f)) k =
      ∑ i : Fin n, if h : (f i).1 < w then
        ((f i).2 : ZMod 2) * value 2 (B ⟨(f i).1,h⟩) k else 0 := by
  rw [applySparse_value (by decide : (2 : Nat) = 2 ∨ 2 = 3) B hB]
  simp only [SparseRow.coefficient_ofIndexed, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (f i).1 < w
  · rw [dif_pos h, Finset.sum_eq_single (⟨(f i).1,h⟩ : Fin w)]
    · simp
    · intro j _ hj
      have hne : (f i).1 ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [hne]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hne : (f i).1 ≠ j.val := fun he => h (by simpa [he] using j.isLt)
    simp [hne]

/-- One XOR word per nonzero factor pair. -/
def packedWordWith (d : Decomposition Int Vertex Term47)
    (slices : Mode → Fin 256 → Row) (s : Term47) (m : Mode) : Nat :=
  applyBinary (slices m) (pairInput d s m)

private theorem applySlice_eq (p : BinaryPoint) (mask : Nat)
    (s : Term47) (m : Mode) :
    applySparse 2 (packedSlice mask m) (pairInput (binaryInt p) s m) =
      ⟨packedWordWith (binaryInt p) (packedSlice mask) s m,0⟩ := by
  have hn : (fun j => normalize 2 (packedSlice mask m j)) = packedSlice mask m := by
    funext j
    simp [normalize, add, packedSlice]
  simpa only [hn, packedWordWith] using
    (applySparse_two_eq (packedSlice mask m) (pairInput (binaryInt p) s m))

private theorem packed_value_eq (p : BinaryPoint) (mask : Nat)
    (s : Term47) (m : Mode) (a : MatEntry) :
    value 2 ⟨packedWordWith (binaryInt p) (packedSlice mask) s m,0⟩
        (entryNumber a).val =
      value 2 (applySparse 2 (dualRow mask)
        (binaryOriginal p (variableNumber 47 (s,m,a)))) 0 := by
  rw [← applySlice_eq, original_eq_indexed]
  unfold pairInput
  rw [indexed_value (packedSlice mask m) (packedSlice_valid mask m),
    indexed_value (dualRow mask) (dualRow_valid mask)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dif_pos j.isLt,
    dif_pos (equationNumber (place m a (pairNumber.symm j))).isLt]
  rw [packedSlice_value]

private theorem dualBinary_cases (mask : Nat) (xs : SparseRow.Row) :
    applyBinary (dualRow mask) xs = 0 ∨ applyBinary (dualRow mask) xs = 1 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases x with ⟨j,c⟩
    by_cases hj : j < 4096
    · by_cases hc : c % (2 : Int) = 1
      · rcases ih with ht | ht <;> cases hb : mask.testBit j <;>
          simp [applyBinary, hj, hc, dualRow, hb, ht]
      · simpa [applyBinary, hj, hc] using ih
    · simpa [applyBinary, hj] using ih

private theorem dual_apply_cases (mask : Nat) (xs : SparseRow.Row) :
    applySparse 2 (dualRow mask) xs = zero ∨
      applySparse 2 (dualRow mask) xs = ⟨1,0⟩ := by
  have hn : (fun j => normalize 2 (dualRow mask j)) = dualRow mask := by
    funext j
    simp [normalize, dualRow, add]
  have he : applySparse 2 (dualRow mask) xs = ⟨applyBinary (dualRow mask) xs,0⟩ := by
    simpa only [hn] using (applySparse_two_eq (dualRow mask) xs)
  rcases dualBinary_cases mask xs with h | h
  · exact Or.inl (by simpa [zero,h] using he)
  · exact Or.inr (by simpa [h] using he)

theorem dualCheck_of_word (p : BinaryPoint) (mask : Nat)
    (s : Term47) (m : Mode) (a : MatEntry)
    (h : packedWordWith (binaryInt p) (packedSlice mask) s m = 0) :
    dualCheck p mask (variableNumber 47 (s,m,a)) = true := by
  have hv := packed_value_eq p mask s m a
  rw [h] at hv
  change value 2 zero (entryNumber a).val = _ at hv
  rw [value_zero] at hv
  unfold dualCheck
  rcases dual_apply_cases mask (binaryOriginal p (variableNumber 47 (s,m,a))) with h0 | h1
  · exact decide_eq_true h0
  · rw [h1] at hv
    exact False.elim ((by decide : (0 : ZMod 2) ≠ value 2 (⟨1,0⟩ : Row) 0) hv)

/-- Compact literal data require both exact source-binding equalities.
The conclusion is the original dualCheck on the original Jacobian. -/
theorem dualCheck_of_all_words (p : BinaryPoint) (mask : Nat)
    (d : Decomposition Int Vertex Term47) (slices : Mode → Fin 256 → Row)
    (hd : d = binaryInt p)
    (hslices : ∀ m j, slices m j = packedSlice mask m j)
    (h : ∀ s m, packedWordWith d slices s m = 0) :
    ∀ i, dualCheck p mask i = true := by
  subst d
  have he : slices = packedSlice mask := by
    funext m j
    exact hslices m j
  subst slices
  intro i
  obtain ⟨⟨s,m,a⟩, rfl⟩ := (variableNumber 47).surjective i
  exact dualCheck_of_word p mask s m a (h s m)

def maskedPoint (factor : Term47 → Mode → Nat) :
    Decomposition Int Vertex Term47 where
  u s a := if (factor s .u).testBit (entryIndex a) then 1 else 0
  v s a := if (factor s .v).testBit (entryIndex a) then 1 else 0
  w s a := if (factor s .w).testBit (entryIndex a) then 1 else 0

theorem point_eq_of_fields (p q : Decomposition Int Vertex Term47)
    (hu : p.u = q.u) (hv : p.v = q.v) (hw : p.w = q.w) : p = q := by
  cases p with
  | mk u v w =>
    cases q with
    | mk u' v' w' =>
      change u = u' at hu
      change v = v' at hv
      change w = w' at hw
      cases hu
      cases hv
      cases hw
      rfl

theorem all_of_blocks16 {n : Nat} [NeZero n] (P : Fin n → Prop) (m : Nat)
    (hm : n ≤ 16*m)
    (h : ∀ b : Fin m, ∀ j : Fin 16, P (Fin.ofNat n (16*b.val+j.val))) :
    ∀ i, P i := by
  intro i
  have hil := i.isLt
  let b : Fin m := ⟨i.val / 16, by omega⟩
  let j : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat n (16*b.val+j.val) = i := by
    apply Fin.ext
    change (16*(i.val/16)+i.val%16)%n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [← hi]
  exact h b j

end Brent.Paper2.BinaryLift.Packed
