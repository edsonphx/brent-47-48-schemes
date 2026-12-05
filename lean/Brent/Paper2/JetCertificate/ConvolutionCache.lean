import Brent.Paper2.JetCertificate.PackedTensor

/-! Exact reuse of the V-W convolution across all seven output degrees.
The cache is derived solely from the supplied packed factors, never from
an external certificate. For positive total degrees 1..6 there are 83
ordered triples; the shared V-W convolution uses only 28 degree pairs.
The public packed contraction and the signed-radix soundness proofs are
unchanged. -/
namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators

/-- Skip multiplication when either packed factor is literally zero.
The exact integer product remains the specification. -/
def sparsePackedMul (a b : Int) : Int :=
  if a = 0 then 0 else if b = 0 then 0 else a * b

theorem sparsePackedMul_eq (a b : Int) : sparsePackedMul a b = a * b := by
  by_cases ha : a = 0
  · simp [sparsePackedMul, ha]
  · by_cases hb : b = 0 <;> simp [sparsePackedMul, ha, hb]

/-- Cache seven homogeneous V-W coefficients for every summand. -/
def packedVWRows (p : PackedFactors) : Array (Array Int) :=
  let pairs := Array.ofFn (fun k : Degree => degreePairs k.val 0)
  Array.ofFn (fun k : Degree => Array.ofFn (fun s : Term48 =>
    ∑ b ∈ pairs.getD k.val ∅, sparsePackedMul (p b.1 s .v) (p b.2 s .w)))

theorem packedVWRows_getD (p : PackedFactors) (k : Degree) (s : Term48) :
    ((packedVWRows p).getD k.val #[]).getD s.val 0 =
      packedPairSum p k.val s 0 := by
  simp only [packedVWRows, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, dif_pos k.isLt, dif_pos s.isLt, Option.getD_some,
    packedPairSum, sparsePackedMul_eq]

/-- The degree constraint depends only on d-i, not on d and i separately. -/
theorem degreePairs_sub (d i : Degree) (h : i.val ≤ d.val) :
    degreePairs d.val i = degreePairs (d.val-i.val) 0 := by
  ext b
  simp [degreePairs,weight] <;> omega

theorem degreePairs_empty (d i : Degree) (h : d.val < i.val) :
    degreePairs d.val i = ∅ := by
  ext b
  simp [degreePairs,weight] <;> omega

def cachedVW (a : Array (Array Int)) (d i : Degree) (s : Term48) : Int :=
  if i.val ≤ d.val then ((a.getD (d.val-i.val) #[]).getD s.val 0) else 0

theorem cachedVW_eq (p : PackedFactors) (d i : Degree) (s : Term48) :
    cachedVW (packedVWRows p) d i s = packedPairSum p d.val s i := by
  by_cases h : i.val ≤ d.val
  · let k : Degree := ⟨d.val-i.val,
      lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩
    rw [cachedVW,if_pos h]
    change ((packedVWRows p).getD k.val #[]).getD s.val 0 = _
    rw [packedVWRows_getD]
    unfold packedPairSum
    change (∑ b ∈ degreePairs (d.val-i.val) 0,
      p b.1 s .v * p b.2 s .w) = _
    rw [degreePairs_sub d i h]
  · rw [cachedVW,if_neg h]
    simp [packedPairSum,degreePairs_empty d i (Nat.lt_of_not_ge h)]

def packedTensorWithVW (p : PackedFactors) (a : Array (Array Int))
    (d : Degree) : Int :=
  ∑ s : Term48, ∑ i : Degree,
    let vw := cachedVW a d i s
    if vw = 0 then 0 else sparsePackedMul (p i s .u) vw

theorem packedTensorWithVW_eq (p : PackedFactors) (d : Degree) :
    packedTensorWithVW p (packedVWRows p) d =
      packedTensorWithFactors p d.val := by
  unfold packedTensorWithVW packedTensorWithFactors
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  rw [cachedVW_eq]
  simp only [packedPairSum,Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn,dif_pos i.isLt,Option.getD_some,sparsePackedMul_eq]

/-- The complete node-local cache is materialized once and reused by
the six positive-degree tests. No evaluation at degree zero is required. -/
def positiveConvolutionCheck (p : PackedFactors) : Bool :=
  let a := packedVWRows p
  (Array.ofFn (fun d : Degree =>
    if d.val = 0 then true else decide (packedTensorWithVW p a d = 0))).all id

theorem positiveConvolutionCheck_sound (p : PackedFactors)
    (h : positiveConvolutionCheck p = true) (d : Degree) (hd : 0 < d.val) :
    packedTensorWithFactors p d.val = 0 := by
  let a := packedVWRows p
  let b := Array.ofFn (fun k : Degree =>
    if k.val = 0 then true else decide (packedTensorWithVW p a k = 0))
  have hb : b.all id = true := h
  have hi : d.val < b.size := by simpa only [b,Array.size_ofFn] using d.isLt
  have he := Array.all_eq_true.mp hb d.val hi
  have hz : packedTensorWithVW p a d = 0 := by
    apply of_decide_eq_true
    simpa only [b,Array.getElem_ofFn,id_eq,if_neg (Nat.ne_of_gt hd)] using he
  rw [← packedTensorWithVW_eq p d]
  exact hz

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.sparsePackedMul_eq
#print axioms Brent.Paper2.JetCertificate.packedTensorWithVW_eq
#print axioms Brent.Paper2.JetCertificate.positiveConvolutionCheck_sound
