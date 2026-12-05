import Brent.Paper2.JetCertificate.SimplexInterpolation
import Brent.Paper2.JetCertificate.LinearBinding
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The independent certificate's semantics, before importing any large
witness. The coefficient arrays have the exact ordered Brent variables.
Every degree of the cubic tensor is the sum of all ordered triples of
homogeneous factors with that total degree. In particular this includes
the new degree-d correction with both other factors constant. -/
namespace Brent.Paper2.JetCertificate
open Brent MvPolynomial
open scoped BigOperators

abbrev Degree := Fin 7
abbrev Powers := Degree × Degree × Degree
abbrev ZPoly := MvPolynomial Transverse Int
abbrev JetRows := (d : Degree) → Fin (words d.val).length → V → Int

def wordAt (d : Degree) (i : Fin (words d.val).length) : List Transverse :=
  (words d.val).get i

def wordValue (z : Transverse → Int) : List Transverse → Int
  | [] => 1
  | i :: w => z i * wordValue z w

noncomputable def wordPoly : List Transverse → ZPoly
  | [] => 1
  | i :: w => X i * wordPoly w

theorem wordPoly_hom (w : List Transverse) :
    (wordPoly w).IsHomogeneous w.length := by
  induction w with
  | nil => exact isHomogeneous_one _ _
  | cons i w ih =>
    simpa [wordPoly,Nat.add_comm] using
      (isHomogeneous_X Int i).mul ih

theorem eval_wordPoly (z : Transverse → Int) (w : List Transverse) :
    eval z (wordPoly w) = wordValue z w := by
  induction w with
  | nil => simp [wordPoly,wordValue]
  | cons i w ih => simp [wordPoly,wordValue,ih]

noncomputable def homogeneousFactor (c : JetRows) (d : Degree) (x : V) : ZPoly :=
  ∑ i : Fin (words d.val).length, C (c d i x) * wordPoly (wordAt d i)

theorem homogeneousFactor_hom (c : JetRows) (d : Degree) (x : V) :
    (homogeneousFactor c d x).IsHomogeneous d.val := by
  apply IsHomogeneous.sum
  intro i _
  have h : (wordAt d i).length = d.val :=
    length_of_mem_words (List.get_mem _ _)
  simpa only [h] using (wordPoly_hom (wordAt d i)).C_mul (c d i x)

/-- A node-local evaluation plan. The same support and integer weights
can be reused across all 2304 coordinates without decoding coefficients
whose monomials vanish at this node. -/
structure NodePlan where
  active : (d : Degree) → Finset (Fin (words d.val).length)
  weightAt : (d : Degree) → Fin (words d.val).length → Int

/-- An externally supplied plan is untrusted: every retained weight must
be exact, and every omitted monomial must evaluate to zero. -/
def NodePlan.Valid (w : NodePlan) (z : Transverse → Int) : Prop :=
  ∀ d i, (if i ∈ w.active d then w.weightAt d i else 0) =
    wordValue z (wordAt d i)

/-- Default exact sparse plan, without any new certificate data. -/
def nodePlan (z : Transverse → Int) : NodePlan where
  active d := Finset.univ.filter (fun i => wordValue z (wordAt d i) ≠ 0)
  weightAt d i := wordValue z (wordAt d i)

theorem nodePlan_valid (z : Transverse → Int) : (nodePlan z).Valid z := by
  intro d i
  by_cases h : wordValue z (wordAt d i) = 0 <;> simp [nodePlan,h]

def factorValueWithPlan (c : JetRows) (w : NodePlan)
    (d : Degree) (x : V) : Int :=
  ∑ i ∈ w.active d, c d i x * w.weightAt d i

/-- Exact agreement with the original dense sum, including arbitrary
signed coefficients and arbitrary integer evaluation nodes. -/
theorem factorValueWithPlan_eq_dense (c : JetRows) (z : Transverse → Int)
    (w : NodePlan) (hw : w.Valid z) (d : Degree) (x : V) :
    factorValueWithPlan c w d x =
      ∑ i : Fin (words d.val).length, c d i x * wordValue z (wordAt d i) := by
  unfold factorValueWithPlan
  calc
    (∑ i ∈ w.active d, c d i x * w.weightAt d i) =
        ∑ i ∈ w.active d, c d i x * wordValue z (wordAt d i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hw d i
      rw [if_pos hi] at h
      rw [h]
    _ = ∑ i : Fin (words d.val).length, c d i x * wordValue z (wordAt d i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have h := hw d i
      rw [if_neg hi] at h
      rw [← h,mul_zero]

def factorValue (c : JetRows) (z : Transverse → Int) (d : Degree) (x : V) : Int :=
  factorValueWithPlan c (nodePlan z) d x

theorem factorValue_eq_dense (c : JetRows) (z : Transverse → Int)
    (d : Degree) (x : V) :
    factorValue c z d x =
      ∑ i : Fin (words d.val).length, c d i x * wordValue z (wordAt d i) :=
  factorValueWithPlan_eq_dense c z (nodePlan z) (nodePlan_valid z) d x

theorem factorValueWithPlan_eq (c : JetRows) (z : Transverse → Int)
    (w : NodePlan) (hw : w.Valid z) (d : Degree) (x : V) :
    factorValueWithPlan c w d x = factorValue c z d x :=
  (factorValueWithPlan_eq_dense c z w hw d x).trans
    (factorValue_eq_dense c z d x).symm

/-- Materialize a single degree at a time. The active support and its
weights are constructed outside the coordinate loop. This representation
also permits concrete, bounded per-node/per-degree replay certificates. -/
def factorRowWithPlan (c : JetRows) (w : NodePlan) (d : Degree) : Array Int :=
  let active := w.active d
  let weights := Array.ofFn (fun i : Fin (words d.val).length => w.weightAt d i)
  Array.ofFn (fun j : Fin 2304 =>
    ∑ i ∈ active, c d i ((variableNumber 48).symm j) * weights.getD i.val 0)

theorem factorRowWithPlan_getD (c : JetRows) (w : NodePlan)
    (d : Degree) (x : V) :
    (factorRowWithPlan c w d).getD (variableNumber 48 x).val 0 =
      factorValueWithPlan c w d x := by
  simp only [factorRowWithPlan, factorValueWithPlan, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, dif_pos (variableNumber 48 x).isLt,
    Option.getD_some, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dif_pos i.isLt, Option.getD_some]

def nodeFactorRows (c : JetRows) (w : NodePlan) : Array (Array Int) :=
  Array.ofFn (factorRowWithPlan c w)

def nodeFactorAt (a : Array (Array Int)) (d : Degree) (x : V) : Int :=
  (a.getD d.val #[]).getD (variableNumber 48 x).val 0

theorem nodeFactorAt_rows (c : JetRows) (w : NodePlan) (d : Degree) (x : V) :
    nodeFactorAt (nodeFactorRows c w) d x = factorValueWithPlan c w d x := by
  simp only [nodeFactorAt, nodeFactorRows, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, dif_pos d.isLt, Option.getD_some]
  simpa only [Array.getD_eq_getD_getElem?] using
    factorRowWithPlan_getD c w d x

theorem nodeFactorAt_eq (c : JetRows) (z : Transverse → Int)
    (w : NodePlan) (hw : w.Valid z) :
    nodeFactorAt (nodeFactorRows c w) = factorValue c z := by
  funext d x
  exact (nodeFactorAt_rows c w d x).trans (factorValueWithPlan_eq c z w hw d x)

theorem eval_homogeneousFactor (c : JetRows) (z : Transverse → Int)
    (d : Degree) (x : V) :
    eval z (homogeneousFactor c d x) = factorValue c z d x := by
  rw [factorValue_eq_dense]
  simp only [homogeneousFactor,map_sum,map_mul,eval_C,eval_wordPoly]

def weight (p : Powers) : Nat := p.1.val + p.2.1.val + p.2.2.val

noncomputable def tensorTerm (c : JetRows) (p : Powers) (s : Term48) (e : E) : ZPoly :=
  homogeneousFactor c p.1 (s,.u,e.1) *
  homogeneousFactor c p.2.1 (s,.v,e.2.1) *
  homogeneousFactor c p.2.2 (s,.w,e.2.2)

theorem tensorTerm_hom (c : JetRows) (p : Powers) (s : Term48) (e : E) :
    (tensorTerm c p s e).IsHomogeneous (weight p) :=
  ((homogeneousFactor_hom c p.1 _).mul
    (homogeneousFactor_hom c p.2.1 _)).mul
    (homogeneousFactor_hom c p.2.2 _)

noncomputable def residual (c : JetRows) (d : Nat) (e : E) : ZPoly :=
  ∑ s : Term48, ∑ p : Powers, if weight p = d then tensorTerm c p s e else 0

theorem residual_hom (c : JetRows) (d : Nat) (e : E) :
    (residual c d e).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro s _
  apply IsHomogeneous.sum
  intro p _
  split_ifs with hp
  · exact hp ▸ tensorTerm_hom c p s e
  · exact isHomogeneous_zero _ _ _

def nodeTerm (v : Degree → V → Int) (p : Powers) (s : Term48) (e : E) : Int :=
  v p.1 (s,.u,e.1) * v p.2.1 (s,.v,e.2.1) * v p.2.2 (s,.w,e.2.2)

def tensorValue (v : Degree → V → Int) (d : Nat) (e : E) : Int :=
  ∑ s : Term48, ∑ p : Powers, if weight p = d then nodeTerm v p s e else 0

theorem eval_residual (c : JetRows) (z : Transverse → Int) (d : Nat) (e : E) :
    eval z (residual c d e) = tensorValue (factorValue c z) d e := by
  simp only [residual,tensorValue,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp [tensorTerm,nodeTerm,eval_homogeneousFactor]

def integerNode (j : NodeIndex) : Transverse → Int := fun i => node j i

/-- Natural exact integer checks imply a polynomial identity. Interpolation
is used only over Q and injectivity of Z -> Q reflects the result to Z. -/
theorem residual_zero_of_nodes (c : JetRows) (d : Nat) (hd : d ≤ 6) (e : E)
    (h : ∀ j : NodeIndex, tensorValue (factorValue c (integerNode j)) d e = 0) :
    residual c d e = 0 := by
  let f : Int →+* Rat := Int.castRingHom Rat
  have hf : Function.Injective f := Int.cast_injective
  apply (MvPolynomial.map_injective f hf)
  rw [map_zero]
  apply homogeneous_zero_of_nodes _ hd ((residual_hom c d e).map f)
  intro j
  have he := congrArg f (eval_residual c (integerNode j) d e)
  rw [h j,map_zero] at he
  rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
  simpa [f,integerNode] using he

noncomputable def totalFactor (c : JetRows) (x : V) : ZPoly :=
  ∑ d : Degree, homogeneousFactor c d x

noncomputable def totalTensor (c : JetRows) (e : E) : ZPoly :=
  ∑ s : Term48, totalFactor c (s,.u,e.1) *
    totalFactor c (s,.v,e.2.1) * totalFactor c (s,.w,e.2.2)

/-- This expansion uses the actual trilinear Brent tensor, not a
substitute system of homogeneous equations. -/
theorem totalTensor_expand (c : JetRows) (e : E) :
    totalTensor c e = ∑ s : Term48, ∑ p : Powers, tensorTerm c p s e := by
  unfold totalTensor totalFactor tensorTerm
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]

theorem coeff_totalTensor (c : JetRows) (e : E) (a : Exponent) :
    coeff a (totalTensor c e) = coeff a (residual c a.degree e) := by
  rw [totalTensor_expand]
  simp only [coeff_sum,residual]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : weight p = a.degree
  · simp [hp]
  · rw [if_neg hp,coeff_zero]
    exact (tensorTerm_hom c p s e).coeff_eq_zero (Ne.symm hp)

/-- Once the seven homogeneous identities have been checked, the actual
tensor agrees with its constant tensor modulo the seventh ideal power. -/
theorem totalTensor_mod_seventh (c : JetRows) (e : E)
    (h : ∀ d : Nat, 1 ≤ d → d ≤ 6 → residual c d e = 0) :
    totalTensor c e - residual c 0 e ∈ idealOfVars Transverse Int ^ 7 := by
  rw [mem_pow_idealOfVars_iff']
  intro a ha
  rw [coeff_sub,coeff_totalTensor]
  by_cases h0 : a.degree = 0
  · rw [h0,sub_self]
  · rw [h a.degree (by omega) (by omega),coeff_zero,
      (residual_hom c 0 e).coeff_eq_zero h0,sub_self]

/-- Degree zero is attached to the original integral ordered point. -/
def HasOriginalConstant (c : JetRows) : Prop :=
  ∀ i : Fin (words 0).length, ∀ x : V, c 0 i x = dps48Int.coordinates x

/-- Degree one is attached to the archived ten independently selected rows. -/
def HasOriginalLinear (c : JetRows) : Prop :=
  ∀ i : Fin (words 1).length, ∀ x : V,
    c 1 i x = linearInt (Fin.ofNat 10 i.val) x

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.factorValueWithPlan_eq_dense
#print axioms Brent.Paper2.JetCertificate.residual_zero_of_nodes
#print axioms Brent.Paper2.JetCertificate.coeff_totalTensor
#print axioms Brent.Paper2.JetCertificate.totalTensor_mod_seventh
