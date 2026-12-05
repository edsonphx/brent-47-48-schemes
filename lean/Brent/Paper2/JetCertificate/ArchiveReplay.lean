import Brent.Paper2.JetCertificate.ArchiveData
import Brent.Paper2.JetCertificate.TightPacking
import Brent.Paper2.JetCertificate.ConvolutionCache
import Brent.Paper2.JetCertificate.ArchiveChunkReplay

/-! FINITRIX: concrete, independently checkable archive consumer.
The original integer rows are used at every degree. No regenerated tensor
value or external decision is trusted. Each node uses one sparse weight
table and one factor table, and checks its bounds and six exact packed
contractions using the existing signed-radix soundness theorem. -/
namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators

def archivedRows : JetRows := fun d i x =>
  if d.val = 0 then dps48Int.coordinates x
  else if d.val = 1 then linearInt (Fin.ofNat 10 i.val) x
  else archiveCoeff d.val i.val (variableNumber 48 x).val

theorem archivedRows_constant : HasOriginalConstant archivedRows := by
  intro i x
  rfl

theorem archivedRows_linear : HasOriginalLinear archivedRows := by
  intro i x
  rfl

theorem archivedRows_higher (d : Degree) (i : Fin (words d.val).length)
    (x : V) (hd : 2 ≤ d.val) :
    archivedRows d i x = archiveCoeff d.val i.val (variableNumber 48 x).val := by
  simp [archivedRows, show d.val ≠ 0 by omega, show d.val ≠ 1 by omega]

/-- Array order agrees with the original summand/mode/row-major storage. -/
theorem archived_coordinate_order :
    ∀ (s : Term48) (m : Mode) (a : MatEntry),
      (variableNumber 48 (s,m,a)).val = factorIndex s.val m a := by
  decide +kernel

/-- Evaluate the ten node coordinates once and traverse the exact
monomial list once per degree. The arrays have no externally supplied
weights and no independently chosen monomial ordering. -/
/-- A zero coordinate annihilates the entire monomial. Stop before
recursing into the remaining factors; do not change the word order. -/
def sparseWordValue (z : Transverse → Int) : List Transverse → Int
  | [] => 1
  | i :: w =>
    let a := z i
    if a = 0 then 0 else a * sparseWordValue z w

theorem sparseWordValue_eq (z : Transverse → Int) (w : List Transverse) :
    sparseWordValue z w = wordValue z w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases h : z i = 0
    · simp [sparseWordValue, wordValue, h]
    · simp [sparseWordValue, wordValue, h, ih]

/-- Select the simplex word once, not once for each of its ten
coordinate counts. The exact integer node remains the specification. -/
def replayCoordinates (j : NodeIndex) : Array Int :=
  let w := nodeWord j
  Array.ofFn (fun i : Transverse => (w.count i : Int))

theorem replayCoordinates_getD (j : NodeIndex) (i : Transverse) :
    (replayCoordinates j).getD i.val 0 = integerNode j i := by
  simp only [replayCoordinates, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, dif_pos i.isLt, Option.getD_some, integerNode, node]

def replayWeights (j : NodeIndex) : Array (Array Int) :=
  let z := replayCoordinates j
  Array.ofFn (fun d : Degree =>
    (words d.val).toArray.map (sparseWordValue (fun i => z.getD i.val 0)))

def replayWeight (w : Array (Array Int)) (d : Degree)
    (i : Fin (words d.val).length) : Int :=
  (w.getD d.val #[]).getD i.val 0

theorem replayWeight_eq (j : NodeIndex) (d : Degree)
    (i : Fin (words d.val).length) :
    replayWeight (replayWeights j) d i = wordValue (integerNode j) (wordAt d i) := by
  have hz : (fun k : Transverse =>
      (replayCoordinates j).getD k.val 0) = integerNode j :=
    funext (replayCoordinates_getD j)
  simp [replayWeight, replayWeights, wordAt, List.get_eq_getElem,
    d.isLt, i.isLt, hz, sparseWordValue_eq]

def replayPlan (j : NodeIndex) : NodePlan :=
  let w := replayWeights j
  { active := fun d => Finset.univ.filter (fun i => replayWeight w d i ≠ 0)
    weightAt := replayWeight w }

theorem replayPlan_valid (j : NodeIndex) : (replayPlan j).Valid (integerNode j) := by
  intro d i
  change (if i ∈ Finset.univ.filter
    (fun k => replayWeight (replayWeights j) d k ≠ 0)
    then replayWeight (replayWeights j) d i else 0) =
      wordValue (integerNode j) (wordAt d i)
  rw [← replayWeight_eq j d i]
  by_cases h : replayWeight (replayWeights j) d i = 0 <;> simp [h]

/-- Check the bound on the actual materialized integer factor values. -/
def rowsCheck (a : Array (Array Int)) : Bool :=
  a.all (fun row => row.all (fun x => decide (|x| ≤ valueBound)))

theorem rowsCheck_sound (a : Array (Array Int)) (h : rowsCheck a = true) :
    NodeBound (nodeFactorAt a) := by
  intro d x
  let k := (variableNumber 48 x).val
  change |(a.getD d.val #[]).getD k 0| ≤ valueBound
  by_cases hd : d.val < a.size
  · have hr : (a[d.val]'hd).all (fun v => decide (|v| ≤ valueBound)) = true :=
      Array.all_eq_true.mp h d.val hd
    by_cases hk : k < (a[d.val]'hd).size
    · have hv : |(a[d.val]'hd)[k]'hk| ≤ valueBound :=
        of_decide_eq_true (Array.all_eq_true.mp hr k hk)
      simpa only [Array.getD_eq_getD_getElem?, Array.getD_getElem?,
        dif_pos hd, dif_pos hk] using hv
    · simp [Array.getD_eq_getD_getElem?, Array.getD_getElem?, hd, hk, valueBound]
  · simp [Array.getD_eq_getD_getElem?, Array.getD_getElem?, hd, valueBound]

/-- Degree zero is the original nonzero tensor; only positive degrees
are tested for vanishing. Every contraction uses the same packed rows. -/
def positivePackedCheck (p : PackedFactors) : Bool :=
  positiveConvolutionCheck p

theorem positivePackedCheck_sound (p : PackedFactors)
    (h : positivePackedCheck p = true) (d : Degree) (hd : 0 < d.val) :
    packedTensorWithFactors p d.val = 0 :=
  positiveConvolutionCheck_sound p h d hd

/-- Check the tighter bound on each degree, using the same factor table
as the exact packed arithmetic. Missing entries have the specification's
zero fallback, which also satisfies the bound. -/
def tightRowsCheck (a : Array (Array Int)) : Bool :=
  (Array.ofFn (fun d : Degree =>
    (a.getD d.val #[]).all (fun v => decide (|v| ≤ tightBound d)))).all id

theorem tightRowsCheck_sound (a : Array (Array Int))
    (h : tightRowsCheck a = true) : TightNodeBound (nodeFactorAt a) := by
  intro d x
  unfold tightRowsCheck at h
  have hd : d.val < (Array.ofFn (fun k : Degree =>
      (a.getD k.val #[]).all (fun v => decide (|v| ≤ tightBound k)))).size := by
    simpa using d.isLt
  have hr := Array.all_eq_true.mp h d.val hd
  simp only [Array.getElem_ofFn, id_eq] at hr
  let row := a.getD d.val #[]
  let k := (variableNumber 48 x).val
  change |row.getD k 0| ≤ tightBound d
  by_cases hk : k < row.size
  · have hv : |row[k]'hk| ≤ tightBound d :=
      of_decide_eq_true (Array.all_eq_true.mp hr k hk)
    simpa only [Array.getD_eq_getD_getElem?, Array.getD_getElem?,
      dif_pos hk] using hv
  · simpa only [Array.getD_eq_getD_getElem?, Array.getD_getElem?,
      dif_neg hk, abs_zero] using tightBound_nonneg d

def checkNode (j : NodeIndex) : Bool :=
  let a := archiveReplayRows archivedRows (replayPlan j)
  let p := tightPackedFactorRows (nodeFactorAt a)
  tightRowsCheck a && positivePackedCheck (packedFactorAt p)

theorem checkNode_sound (j : NodeIndex) (h : checkNode j = true) :
    NodeBound (factorValue archivedRows (integerNode j)) ∧
    (∀ d : Degree, 0 < d.val →
      packedTensor (factorValue archivedRows (integerNode j)) d.val = 0) := by
  let a := archiveReplayRows archivedRows (replayPlan j)
  let p := tightPackedFactorRows (nodeFactorAt a)
  have hparts : tightRowsCheck a = true ∧ positivePackedCheck (packedFactorAt p) = true :=
    Bool.and_eq_true_iff.mp h
  have ha : nodeFactorAt a = factorValue archivedRows (integerNode j) :=
    (archiveReplayRows_eq archivedRows (replayPlan j) archivedRows_higher).trans
      (nodeFactorAt_eq archivedRows (integerNode j) (replayPlan j) (replayPlan_valid j))
  have hb : TightNodeBound (nodeFactorAt a) := tightRowsCheck_sound a hparts.1
  constructor
  · exact ha ▸ hb.toOriginal
  · intro d hd
    have hp := positivePackedCheck_sound (packedFactorAt p) hparts.2 d hd
    have hp' : packedFactorAt p = tightPackFactor (nodeFactorAt a) :=
      tightPackedFactorAt_eq _
    rw [hp'] at hp
    exact ha ▸ tightPacked_implies_original (nodeFactorAt a) d hb hp

/-- Layout validation also rejects a high digit outside the declared
384-coordinate chunk. This is separate from tensor identity checking. -/
def archiveBlockCheck (d b n : Nat) : Bool :=
  let a := archiveBlock d b
  let bound := 2^(384 * storageWidth d)
  decide (a.size = n) &&
    a.all (fun row => decide (row.size = 6) &&
      row.all (fun w => decide (w < bound)))

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.archived_coordinate_order
#print axioms Brent.Paper2.JetCertificate.sparseWordValue_eq
#print axioms Brent.Paper2.JetCertificate.replayCoordinates_getD
#print axioms Brent.Paper2.JetCertificate.replayPlan_valid
#print axioms Brent.Paper2.JetCertificate.tightRowsCheck_sound
#print axioms Brent.Paper2.JetCertificate.checkNode_sound
