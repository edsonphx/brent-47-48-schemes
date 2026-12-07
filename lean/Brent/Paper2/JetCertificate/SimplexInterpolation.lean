import Brent.Paper2.JetCertificate.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact unisolvence on the simplex of sum six, independent of any
numeric rank computation. For alpha of weight six the homogeneous
falling-factorial polynomial
  product_i product_{j < alpha_i} (6 X_i - j * sum X)
vanishes at every different node beta of weight six and is nonzero at
alpha. These polynomials span the homogeneous degree-six submodule by
comparison with its coefficient embedding. Homogenizing by powers of
sum X handles all lower degrees. No characteristic-three interpolation
is asserted: integer coefficient vanishing transfers afterwards. -/
namespace Brent.Paper2.JetCertificate
open MvPolynomial
open scoped BigOperators
noncomputable section

abbrev P := MvPolynomial Transverse Rat
abbrev Simplex := {e : Exponent // e.degree = 6}
abbrev H := homogeneousSubmodule Transverse Rat 6

instance : Fintype Simplex :=
  ((Finsupp.finite_of_degree_le (σ:=Transverse) 6).subset
    (show {e : Exponent | e.degree = 6} ⊆ {e | e.degree ≤ 6} from
      fun _ h => le_of_eq h)).fintype

def sumX : P := ∑ i : Transverse, X i

theorem sumX_hom : sumX.IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X _ _ i)

theorem eval_sumX (a : Simplex) : eval (fun i => (a.val i : Rat)) sumX = 6 := by
  rw [sumX,map_sum]
  simp only [eval_X]
  have he : ∑ i : Transverse, a.val i = 6 := by
    rw [← Finsupp.degree_eq_sum,a.property]
  exact_mod_cast he

def falling (a : Simplex) : P :=
  ∏ i : Transverse, ∏ j ∈ Finset.range (a.val i),
    (C (6 : Rat) * X i - C (j : Rat) * sumX)

theorem falling_hom (a : Simplex) : (falling a).IsHomogeneous 6 := by
  have he : ∑ i : Transverse, a.val i = 6 := by
    rw [← Finsupp.degree_eq_sum,a.property]
  have hfactor (i : Transverse) :
      (∏ j ∈ Finset.range (a.val i),
        (C (6 : Rat) * X i - C (j : Rat) * sumX)).IsHomogeneous (a.val i) := by
    have h := IsHomogeneous.prod (Finset.range (a.val i))
      (fun j : Nat => C (6 : Rat) * X i - C (j : Rat) * sumX)
      (fun _ => (1 : Nat))
      (fun j _ => (isHomogeneous_C_mul_X (6 : Rat) i).sub
        (sumX_hom.C_mul (j : Rat)))
    simpa using h
  have h := IsHomogeneous.prod (Finset.univ : Finset Transverse)
    (fun i => ∏ j ∈ Finset.range (a.val i),
      (C (6 : Rat) * X i - C (j : Rat) * sumX))
    (fun i => a.val i) (fun i _ => hfactor i)
  simpa only [falling,he] using h

def fallingBasis (a : Simplex) : H := ⟨falling a,falling_hom a⟩

def sampleAt (b : Simplex) : P →+* Rat := eval (fun i => (b.val i : Rat))

theorem sample_falling (a b : Simplex) :
    sampleAt b (falling a) =
      ∏ i : Transverse, ∏ j ∈ Finset.range (a.val i),
        (6 * (b.val i : Rat) - (j : Rat) * 6) := by
  unfold falling sampleAt
  simp only [map_prod,map_sub,map_mul,eval_C,eval_X,eval_sumX]

theorem simplex_eq_of_le {a b : Simplex} (h : a.val ≤ b.val) : a = b := by
  have he := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
  rw [map_add,a.property,b.property] at he
  have hz : (b.val-a.val).degree = 0 := by omega
  have hz' := (Finsupp.degree_eq_zero_iff (b.val-a.val)).mp hz
  exact Subtype.ext (le_antisymm h (tsub_eq_zero_iff_le.mp hz'))

theorem sample_falling_other (a b : Simplex) (hab : a ≠ b) :
    sampleAt b (falling a) = 0 := by
  have h : ∃ i : Transverse, b.val i < a.val i := by
    by_contra! hn
    apply hab
    exact simplex_eq_of_le (fun i => hn i)
  obtain ⟨i,hi⟩ := h
  rw [sample_falling]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
  ring

theorem sample_falling_self (a : Simplex) : sampleAt a (falling a) ≠ 0 := by
  rw [sample_falling]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have h : (j : Rat) < (a.val i : Rat) := by
    exact_mod_cast Finset.mem_range.mp hj
  linarith

/-- Coefficients of the correct homogeneous degree determine a
homogeneous polynomial. No dimension theorem for the ambient polynomial
ring is needed. -/
def coefficientMap : H →ₗ[Rat] (Simplex → Rat) where
  toFun p a := coeff a.val p.val
  map_add' p q := by funext a; simp
  map_smul' c p := by
    funext a
    change coeff a.val (c • p.val) = c • coeff a.val p.val
    simp [smul_eq_C_mul]

theorem coefficientMap_injective : Function.Injective coefficientMap := by
  intro p q h
  apply Subtype.ext
  ext e
  by_cases he : e.degree = 6
  · exact congrFun h ⟨e,he⟩
  · rw [IsHomogeneous.coeff_eq_zero p.property he,
      IsHomogeneous.coeff_eq_zero q.property he]

instance homogeneous_finite : FiniteDimensional Rat H :=
  FiniteDimensional.of_injective coefficientMap coefficientMap_injective

def sampleMap : H →ₗ[Rat] (Simplex → Rat) where
  toFun p b := sampleAt b p.val
  map_add' p q := by funext b; exact map_add (sampleAt b) p.val q.val
  map_smul' c p := by
    funext b
    change sampleAt b (c • p.val) = c • sampleAt b p.val
    simp [smul_eq_C_mul,sampleAt]

theorem sampleMap_surjective : Function.Surjective sampleMap := by
  classical
  intro y
  let f : H := ∑ a : Simplex, (y a / sampleAt a (falling a)) • fallingBasis a
  refine ⟨f,?_⟩
  funext b
  change (sampleMap f) b = y b
  rw [show f = ∑ a : Simplex, (y a / sampleAt a (falling a)) • fallingBasis a from rfl,
    map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · change y b / sampleAt b (falling b) * sampleAt b (falling b) = y b
    exact div_mul_cancel₀ _ (sample_falling_self b)
  · intro a _ ha
    change y a / sampleAt a (falling a) * sampleAt b (falling a) = 0
    rw [sample_falling_other a b ha,mul_zero]
  · simp

theorem sampleMap_injective : Function.Injective sampleMap := by
  have hu := LinearMap.finrank_le_finrank_of_injective coefficientMap_injective
  have hr : LinearMap.range sampleMap = ⊤ :=
    LinearMap.range_eq_top.mpr sampleMap_surjective
  have h := LinearMap.finrank_range_add_finrank_ker sampleMap
  rw [hr,finrank_top] at h
  have hdim : Module.finrank Rat H = Module.finrank Rat (Simplex → Rat) := by omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    sampleMap_surjective

/-- A homogeneous degree-six polynomial is zero if its values at the
5005 actually enumerated simplex nodes are all zero. -/
theorem homogeneous_six_zero (p : P) (hp : p.IsHomogeneous 6)
    (hz : ∀ j : NodeIndex, eval (fun i => (node j i : Rat)) p = 0) : p = 0 := by
  have he : sampleMap (⟨p,hp⟩ : H) = sampleMap 0 := by
    funext b
    obtain ⟨j,hj⟩ := node_complete b.val b.property
    have hfun : (fun i : Transverse => (b.val i : Rat)) =
        fun i => (node j i : Rat) := by
      funext i
      rw [hj i]
    change eval (fun i => (b.val i : Rat)) p = _
    rw [hfun,hz]
    simp [sampleMap,sampleAt]
  exact congrArg Subtype.val (sampleMap_injective he)

/-- The same set of nodes detects each lower homogeneous component by
homogenization. This is the argument used by the original verifier. -/
theorem homogeneous_zero_of_nodes (p : P) {d : Nat} (hd : d ≤ 6)
    (hp : p.IsHomogeneous d)
    (hz : ∀ j : NodeIndex, eval (fun i => (node j i : Rat)) p = 0) : p = 0 := by
  have hhom : (p*sumX^(6-d)).IsHomogeneous 6 := by
    have h := hp.mul (sumX_hom.pow (6-d))
    simpa only [one_mul,Nat.add_sub_of_le hd] using h
  have hzero := homogeneous_six_zero (p*sumX^(6-d)) hhom (fun j => by
    rw [map_mul,hz,zero_mul])
  have hx : sumX ≠ 0 := by
    intro hx
    have he := congrArg (eval (fun _ : Transverse => (1 : Rat))) hx
    simp [sumX] at he
  exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ hx)

end
end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.homogeneous_six_zero
#print axioms Brent.Paper2.JetCertificate.homogeneous_zero_of_nodes
