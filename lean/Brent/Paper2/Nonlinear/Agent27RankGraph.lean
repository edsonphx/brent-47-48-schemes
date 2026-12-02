import Brent.Paper2.Nonlinear.Agent27RankCoefficient
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! At the graph boundary the two roots satisfy a genuine quadratic
over the generic base. Do not specialize the seventh indeterminate
inside its fraction field. Instead adjoin a root over the local
coefficient ring, select a prime component lying under the actual
residue, and pass to a fraction field. Monicity ensures that selecting
this component cannot kill a nonzero base coefficient. -/
namespace Brent.Paper2.Nonlinear.Agent27RankGraph
open Agent27RankSource Agent27RankPhysical
open ModularRegularAt
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

variable (o : Fin 2)

def aLift : Local o := ModularRegularAt.lift (ctx o) (A_regular o)
def cgLift : Local o := ModularRegularAt.lift (ctx o) (cg_regular o)
def graphPoly : (Local o)[X] :=
  X^2+(Polynomial.C (cgLift o)*X-Polynomial.C (aLift o))

theorem graph_monic : (graphPoly o).Monic := by
  apply Polynomial.monic_X_pow_add
  apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
      (by
        have h : (Polynomial.C (cgLift o)).degree ≤ 0 := Polynomial.degree_C_le
        have h' := add_le_add h (Polynomial.degree_X_le (R:=Local o))
        exact lt_of_le_of_lt h' (by norm_num))
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)

abbrev G := AdjoinRoot (graphPoly o)
def incl : Local o →+* G o := AdjoinRoot.of (graphPoly o)

theorem mark_a : mark o (aLift o)=CrossRuling.A :=
  (ModularRegularAt.lift_mark (ctx o) (A_regular o)).trans
    Agent27RankReference.A_binding

theorem mark_cg : mark o (cgLift o)=CrossRuling.cg :=
  (ModularRegularAt.lift_mark (ctx o) (cg_regular o)).trans
    Agent27RankReference.cg_binding

theorem graph_at_mark : (graphPoly o).eval₂ (mark o) (CrossRuling.ell o)=0 := by
  simpa [graphPoly,mark_a,mark_cg,pow_two,sub_eq_add_neg,add_assoc]
    using (CrossRuling.root_checks o).1

def graphMark : G o →+* E :=
  AdjoinRoot.lift (mark o) (CrossRuling.ell o) (graph_at_mark o)

theorem graphMark_incl (a : Local o) : graphMark o (incl o a)=mark o a := by
  exact AdjoinRoot.lift_of (graph_at_mark o)

theorem graphMark_root :
    graphMark o (AdjoinRoot.root (graphPoly o))=CrossRuling.ell o :=
  AdjoinRoot.lift_root (graph_at_mark o)

theorem base_mul_ne {a b : Local o} (ha : a≠0) (hb : b≠0) : a*b≠0 := by
  intro h
  have he := congrArg (emb o) h
  rw [map_mul,map_zero] at he
  rcases mul_eq_zero.mp he with h | h
  · exact ha ((emb_inj o) (h.trans (map_zero _).symm))
  · exact hb ((emb_inj o) (h.trans (map_zero _).symm))

/-- Freeness of the monic quadratic quotient implies that all
nonzero elements of the base remain nonzero divisors. -/
theorem incl_regular (a : Local o) (ha : a≠0) (y : G o)
    (h : incl o a*y=0) : y=0 := by
  let B := AdjoinRoot.powerBasisAux' (graph_monic o)
  have hsm : a • y=0 := by
    simpa [Algebra.smul_def,AdjoinRoot.algebraMap_eq,incl] using h
  have hr : a • B.repr y=0 := by
    simpa using congrArg B.repr hsm
  apply B.repr.injective
  ext i
  have hi : a*(B.repr y) i=0 := by
    simpa [Finsupp.smul_apply,smul_eq_mul] using
      congrArg (fun v : Fin (graphPoly o).natDegree →₀ Local o => v i) hr
  have hz : (B.repr y) i=0 := by
    by_contra hn
    exact base_mul_ne o ha hn hi
  simpa using hz

/-- Invert both the nonzero base coefficients and the graph elements
with nonzero residue when selecting a prime component. The residue
itself is not extended to these base denominators. -/
def selection : Submonoid (G o) where
  carrier := {x | ∃ a : Local o, a≠0 ∧ ∃ y : G o,
    graphMark o y≠0 ∧ x=incl o a*y}
  one_mem' := ⟨1,by
    intro h
    have hh := congrArg (emb o) h
    simpa using hh,
    1,by simp,by simp⟩
  mul_mem' := by
    rintro x y ⟨a,ha,u,hu,rfl⟩ ⟨b,hb,v,hv,rfl⟩
    refine ⟨a*b,base_mul_ne o ha hb,u*v,?_,?_⟩
    · rw [map_mul]
      exact mul_ne_zero hu hv
    · rw [map_mul]
      ring

theorem selection_zero : (0 : G o) ∉ selection o := by
  rintro ⟨a,ha,y,hy,h⟩
  have hy0 := incl_regular o a ha y h.symm
  exact hy (by rw [hy0,map_zero])

theorem choose_component :
    ∃ I : Ideal (G o), I.IsPrime ∧
      (∀ y ∈ I, graphMark o y=0) ∧
      (∀ a : Local o, incl o a ∈ I → a=0) := by
  have hd : Disjoint ((⊥ : Ideal (G o)) : Set (G o)) (selection o : Set (G o)) := by
    apply Set.disjoint_left.mpr
    intro y hy hys
    have h0 : y=0 := by simpa using hy
    exact selection_zero o (h0 ▸ hys)
  obtain ⟨I,hI,_,hdis⟩ := Ideal.exists_le_prime_disjoint (selection o) hd
  refine ⟨I,hI,?_,?_⟩
  · intro y hy
    by_contra hn
    apply Set.disjoint_left.mp hdis hy
    exact ⟨1,by
      intro h
      have hh := congrArg (emb o) h
      simpa using hh,
      y,hn,by simp⟩
  · intro a ha
    by_contra hn
    apply Set.disjoint_left.mp hdis ha
    exact ⟨a,hn,1,by simp,by simp⟩

def component : Ideal (G o) := Classical.choose (choose_component o)
theorem component_spec :
    (component o).IsPrime ∧
      (∀ y ∈ component o, graphMark o y=0) ∧
      (∀ a : Local o, incl o a ∈ component o → a=0) :=
  Classical.choose_spec (choose_component o)

instance : (component o).IsPrime := (component_spec o).1

abbrev D := G o ⧸ component o
abbrev GraphField := FractionRing (D o)

def quotientMap : G o →+* D o := Ideal.Quotient.mk (component o)
def quotientMark : D o →+* E :=
  Ideal.Quotient.lift (component o) (graphMark o) (component_spec o).2.1

def baseD : Local o →+* D o := (quotientMap o).comp (incl o)
theorem baseD_inj : Function.Injective (baseD o) := by
  apply (injective_iff_map_eq_zero (baseD o)).mpr
  intro a h
  exact (component_spec o).2.2 a (Ideal.Quotient.eq_zero_iff_mem.mp h)

def graphEmbedding : Local o →+* GraphField o :=
  (algebraMap (D o) (GraphField o)).comp (baseD o)

theorem graphEmbedding_inj : Function.Injective (graphEmbedding o) :=
  (IsFractionRing.injective (D o) (GraphField o)).comp (baseD_inj o)

def polynomialEmbedding : P →+* GraphField o :=
  (graphEmbedding o).comp (algebraMap P (Local o))

theorem polynomialEmbedding_inj : Function.Injective (polynomialEmbedding o) := by
  apply (graphEmbedding_inj o).comp
  intro a b h
  have he := congrArg (emb o) h
  change emb o (algebraMap P (Local o) a)=
    emb o (algebraMap P (Local o) b) at he
  rw [emb,IsLocalization.lift_eq,IsLocalization.lift_eq] at he
  exact IsFractionRing.injective P K he

/-- The whole generic base field embeds. The independent seventh
variable in that field is unused by the physical base coordinates. -/
def baseFieldMap : K →+* GraphField o :=
  IsFractionRing.lift (polynomialEmbedding_inj o)

theorem baseFieldMap_inj : Function.Injective (baseFieldMap o) :=
  (baseFieldMap o).injective

def graphRoot : GraphField o :=
  algebraMap (D o) (GraphField o) (quotientMap o (AdjoinRoot.root (graphPoly o)))
def graphA : GraphField o := graphEmbedding o (aLift o)
def graphCg : GraphField o := graphEmbedding o (cgLift o)
def graphOther : GraphField o := -graphCg o-graphRoot o

theorem graph_root_equation :
    graphRoot o*graphRoot o+graphCg o*graphRoot o-graphA o=0 := by
  have h := AdjoinRoot.eval₂_root (graphPoly o)
  have hh : AdjoinRoot.root (graphPoly o)^2+
      (incl o (cgLift o)*AdjoinRoot.root (graphPoly o)-incl o (aLift o))=0 := by
    simpa [graphPoly,incl] using h
  have hh' := congrArg ((algebraMap (D o) (GraphField o)).comp (quotientMap o)) hh
  simpa [graphRoot,graphCg,graphA,graphEmbedding,baseD,pow_two,sub_eq_add_neg,add_assoc]
    using hh'

theorem graph_other_equation :
    graphOther o*graphOther o+graphCg o*graphOther o-graphA o=0 := by
  unfold graphOther
  linear_combination graph_root_equation o

theorem graph_sum : graphRoot o+graphOther o= -graphCg o := by
  unfold graphOther
  ring

theorem graph_product : graphRoot o*graphOther o= -graphA o := by
  unfold graphOther
  linear_combination -(graph_root_equation o)

end
end Brent.Paper2.Nonlinear.Agent27RankGraph
