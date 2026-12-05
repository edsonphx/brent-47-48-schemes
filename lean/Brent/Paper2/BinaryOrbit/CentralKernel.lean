import Brent.Paper2.BinaryScheme.OrbitTangent
import Mathlib.Tactic

/-! Identify the entire three-dimensional differential kernel, not just
its dimension. The three central vertex scalars have compensating term
rescalings. All cancellation lemmas hold for every table over every field,
with the actual numbered Generator 47 conventions. -/
namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme Brent.Paper2.Orbit
open scoped BigOperators

section Indices

def diagIndex (h : Fin 3) (i : Vertex) : Generator 47 :=
  ⟨16*h.val+5*i.val,by have hh := h.isLt; have hi := i.isLt; omega⟩

def scaleIndex (s : Term47) (m : Fin 2) : Generator 47 :=
  ⟨48+2*s.val+m.val,by have hs := s.isLt; have hm := m.isLt; omega⟩

private theorem diag_lt (h : Fin 3) (i : Vertex) :
    (diagIndex h i).val < 48 := by
  have hh := h.isLt
  have hi := i.isLt
  change 16*h.val+5*i.val < 48
  omega

private theorem scale_ge (s : Term47) (m : Fin 2) :
    48 ≤ (scaleIndex s m).val := by
  change 48 ≤ 48+2*s.val+m.val
  omega

private theorem diag_eq_iff (h k : Fin 3) (i j : Vertex) :
    diagIndex h i = diagIndex k j ↔ h=k ∧ i=j := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    have hi := i.isLt
    have hj := j.isLt
    change 16*h.val+5*i.val = 16*k.val+5*j.val at hv
    have hk : h.val = k.val := by omega
    exact ⟨Fin.ext hk,Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem diag_ne_scale (h : Fin 3) (i : Vertex) (s : Term47) (m : Fin 2) :
    diagIndex h i ≠ scaleIndex s m := by
  intro he
  have hlt := diag_lt h i
  rw [he] at hlt
  exact (not_lt_of_ge (scale_ge s m)) hlt

private theorem diag_h (h : Fin 3) (i : Vertex) :
    Fin.ofNat 3 ((diagIndex h i).val/16) = h := by
  fin_cases h <;> fin_cases i <;> decide

private theorem diag_i₁ (h : Fin 3) (i : Vertex) :
    Fin.ofNat 4 ((diagIndex h i).val/4) = i := by
  fin_cases h <;> fin_cases i <;> decide

private theorem diag_i₂ (h : Fin 3) (i : Vertex) :
    Fin.ofNat 4 (diagIndex h i).val = i := by
  fin_cases h <;> fin_cases i <;> decide

end Indices

section Algebra
variable {K : Type*} [Field K]
variable (d : Decomposition K Vertex Term47)

private theorem diag_coefficient (h : Fin 3) (i : Vertex)
    (s : Term47) (m : Mode) (a b : Vertex) :
    coefficient d (diagIndex h i) (s,m,(a,b)) =
      d.vertexUnitCoefficient h i i s m a b := by
  simp only [coefficient,if_pos (diag_lt h i),diag_h,diag_i₁,diag_i₂]

private theorem scale_direction (t s : Term47) (k j : Fin 2) :
    scalarDirection (R := K) (scaleIndex t k) s j =
      if t=s ∧ k=j then 1 else 0 := by
  have hk := k.isLt
  have hdiv : ((scaleIndex t k).val-48)/2 = t.val := by
    change (48+2*t.val+k.val-48)/2 = t.val
    omega
  have hmod : ((scaleIndex t k).val-48)%2 = k.val := by
    change (48+2*t.val+k.val-48)%2 = k.val
    omega
  simp only [scalarDirection,scale_ge,true_and,hdiv,hmod,Fin.val_inj]

private def vertexEffect (h : Fin 3) (s : Term47) (m : Mode) (a b : Vertex) : K :=
  match m with
  | .u => if h=0 then d.u s (a,b) else if h=1 then -d.u s (a,b) else 0
  | .v => if h=1 then d.v s (a,b) else if h=2 then -d.v s (a,b) else 0
  | .w => if h=0 then -d.w s (a,b) else if h=2 then d.w s (a,b) else 0

private theorem sum_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (v : ι → K) :
    (∑ i : ι, if a=i then v i else 0) = v a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem diag_sum (h : Fin 3) (s : Term47) (m : Mode) (a b : Vertex) :
    (∑ i : Vertex, coefficient d (diagIndex h i) (s,m,(a,b))) =
      vertexEffect d h s m a b := by
  fin_cases h <;> cases m <;>
    simp [diag_coefficient,Decomposition.vertexUnitCoefficient,vertexEffect,sum_delta]

private def scalingEffect (k : Fin 2) (s : Term47) (m : Mode) (a b : Vertex) : K :=
  match m with
  | .u => if k=0 then d.u s (a,b) else 0
  | .v => if k=1 then d.v s (a,b) else 0
  | .w => -d.w s (a,b)

private theorem scale_coefficient_same (s : Term47) (k : Fin 2)
    (m : Mode) (a b : Vertex) :
    coefficient d (scaleIndex s k) (s,m,(a,b)) =
      scalingEffect d k s m a b := by
  have hn := not_lt_of_ge (scale_ge s k)
  fin_cases k <;> cases m <;>
    simp [coefficient,hn,scale_direction,scalingEffect]

private theorem scale_coefficient_other (t s : Term47) (hne : t ≠ s) (k : Fin 2)
    (m : Mode) (a b : Vertex) :
    coefficient d (scaleIndex t k) (s,m,(a,b)) = 0 := by
  have hn := not_lt_of_ge (scale_ge t k)
  cases m <;> simp [coefficient,hn,scale_direction,hne]

private theorem scale_sum (k : Fin 2) (s : Term47) (m : Mode) (a b : Vertex) :
    (∑ t : Term47, coefficient d (scaleIndex t k) (s,m,(a,b))) =
      scalingEffect d k s m a b := by
  rw [Finset.sum_eq_single s]
  · exact scale_coefficient_same d s k m a b
  · intro t _ hne
    exact scale_coefficient_other d t s hne k m a b
  · simp

private theorem orbit_single (g : Generator 47) :
    orbitDifferential d (Pi.single g (1 : K)) = coefficient d g := by
  funext x
  change (∑ h : Generator 47, coefficient d h x * Pi.single g (1 : K) h) =
    coefficient d g x
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [Pi.single_apply,hne,Ne.symm hne]
  · simp

private def alpha (h : Fin 3) : K := if h=1 then 1 else if h=0 then -1 else 0
private def beta (h : Fin 3) : K := if h=2 then 1 else if h=1 then -1 else 0

/-- Central vertex scalar h, compensated by the two term rescalings.
The signs are retained in characteristic two rather than assuming it. -/
def centralBasis (h : Fin 3) : Generator 47 → K :=
    (∑ i : Vertex, Pi.single (diagIndex h i) (1 : K)) +
      alpha h • (∑ s : Term47, Pi.single (scaleIndex s 0) (1 : K)) +
      beta h • (∑ s : Term47, Pi.single (scaleIndex s 1) (1 : K))

theorem centralBasis_zero (h : Fin 3) :
    orbitDifferential d (centralBasis (K := K) h) = 0 := by
  funext x
  rcases x with ⟨s,m,a,b⟩
  simp only [centralBasis,map_add,map_smul,map_sum,orbit_single,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,diag_sum,scale_sum]
  fin_cases h <;> cases m <;> simp [alpha,beta,vertexEffect,scalingEffect] <;> ring

private theorem diag_pivot_sum (h k : Fin 3) :
    (∑ i : Vertex, (Pi.single (diagIndex h i) (1 : K) :
      Generator 47 → K) (diagIndex k 0)) = if h=k then 1 else 0 := by
  by_cases he : h=k
  · subst k
    rw [if_pos rfl,Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      have hn : diagIndex h i ≠ diagIndex h 0 :=
        fun hh => hi ((diag_eq_iff h h i 0).mp hh).2
      simp [Pi.single_apply,hn,Ne.symm hn]
    · simp
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro i _
    have hn : diagIndex h i ≠ diagIndex k 0 :=
      fun hh => he ((diag_eq_iff h k i 0).mp hh).1
    simp [Pi.single_apply,hn,Ne.symm hn]

private theorem scale_pivot_sum (k : Fin 3) (m : Fin 2) :
    (∑ s : Term47, (Pi.single (scaleIndex s m) (1 : K) :
      Generator 47 → K) (diagIndex k 0)) = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  have hn := diag_ne_scale k 0 s m
  simp [Pi.single_apply,hn,Ne.symm hn]

theorem centralBasis_pivot (h k : Fin 3) :
    centralBasis (K := K) h (diagIndex k 0) = if h=k then 1 else 0 := by
  simp only [centralBasis,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,diag_pivot_sum,scale_pivot_sum,mul_zero,add_zero]

theorem centralBasis_independent :
    LinearIndependent K (centralBasis (K := K)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc h
  have hh := congrArg (fun v : Generator 47 → K => v (diagIndex h 0)) hc
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,centralBasis_pivot] at hh
  rw [Finset.sum_eq_single h] at hh
  · simpa using hh
  · intro i _ hi
    simp [hi]
  · simp

end Algebra

/-- The three explicit central directions span the whole binary orbit
differential kernel after any field extension. -/
theorem binary_central_kernel {K : Type*} [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint) :
    Submodule.span K (Set.range (centralBasis (K := K))) =
      LinearMap.ker (orbitDifferential (binaryOver f p)) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact LinearMap.mem_ker.mpr (centralBasis_zero (binaryOver f p) h)
  · rw [finrank_span_eq_card (centralBasis_independent (K := K)),
      Fintype.card_fin,binaryOver_orbit_kernel_dimension f p]

end Brent.Paper2.BinaryOrbit
