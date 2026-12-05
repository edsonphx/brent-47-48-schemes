import Brent.Paper2.Jetrix.SimplexInterpolation
import Brent.Paper2.Jetrix.LinearBinding
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The independent certificate's semantics, before importing any large
witness. The coefficient arrays have the exact ordered Brent variables.
Every degree of the cubic tensor is the sum of all ordered triples of
homogeneous factors with that total degree. In particular this includes
the new degree-d correction with both other factors constant. -/
namespace Brent.Paper2.Jetrix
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

def factorValue (c : JetRows) (z : Transverse → Int) (d : Degree) (x : V) : Int :=
  ∑ i : Fin (words d.val).length, c d i x * wordValue z (wordAt d i)

theorem eval_homogeneousFactor (c : JetRows) (z : Transverse → Int)
    (d : Degree) (x : V) :
    eval z (homogeneousFactor c d x) = factorValue c z d x := by
  simp only [homogeneousFactor,factorValue,map_sum,map_mul,eval_C,eval_wordPoly]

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

end Brent.Paper2.Jetrix

#print axioms Brent.Paper2.Jetrix.residual_zero_of_nodes
#print axioms Brent.Paper2.Jetrix.coeff_totalTensor
#print axioms Brent.Paper2.Jetrix.totalTensor_mod_seventh
