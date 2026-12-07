import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! Exact coefficient ordering in verification/dps48_local.py.
Degrees 0, 1 and 3--6 use combinations_with_replacement in lexicographic
order. Degree 2 uses the archive's different (j,i), i-outer order.
The completeness proof for the simplex nodes does not rely on a sampled
rank or a trusted enumeration count. -/
namespace Brent.Paper2.JetCertificate

abbrev Transverse := Fin 10
abbrev Exponent := Transverse →₀ Nat

/-- Lexicographic enumeration of nondecreasing words with entries
at least lo. The recursion matches combinations_with_replacement. -/
def wordsFrom (lo : Nat) : Nat → List (List Transverse)
  | 0 => [[]]
  | d+1 => (List.range (10-lo)).flatMap fun j =>
      (wordsFrom (lo+j) d).map fun w => Fin.ofNat 10 (lo+j) :: w

def quadraticWords : List (List Transverse) :=
  (List.range 10).flatMap fun i =>
    (List.range (i+1)).map fun j => [Fin.ofNat 10 j, Fin.ofNat 10 i]

def words (d : Nat) : List (List Transverse) :=
  if d = 2 then quadraticWords else wordsFrom 0 d

def wordExponent : List Transverse → Exponent
  | [] => 0
  | i::w => Finsupp.single i 1 + wordExponent w

theorem exponent_degree (w : List Transverse) :
    (wordExponent w).degree = w.length := by
  induction w with
  | nil => simp [wordExponent]
  | cons i w ih =>
    simp only [wordExponent,map_add,Finsupp.degree_single,ih,List.length_cons]
    omega

theorem exponent_apply (w : List Transverse) (i : Transverse) :
    wordExponent w i = w.count i := by
  induction w with
  | nil => simp [wordExponent]
  | cons j w ih =>
    simp [wordExponent,Finsupp.single_apply,ih,List.count_cons,eq_comm,add_comm]

theorem length_of_mem_wordsFrom {lo d : Nat} {w : List Transverse}
    (hw : w ∈ wordsFrom lo d) : w.length = d := by
  induction d generalizing lo w with
  | zero => simpa [wordsFrom] using hw
  | succ d ih =>
    simp only [wordsFrom,List.mem_flatMap,List.mem_map] at hw
    obtain ⟨j,_,u,hu,rfl⟩ := hw
    simp [ih hu]

theorem length_of_mem_words {d : Nat} {w : List Transverse}
    (hw : w ∈ words d) : w.length = d := by
  by_cases hd : d = 2
  · subst d
    simp only [words,if_pos rfl,quadraticWords,List.mem_flatMap,List.mem_map] at hw
    obtain ⟨i,_,j,_,rfl⟩ := hw
    rfl
  · exact length_of_mem_wordsFrom (by simpa [words,hd] using hw)

theorem words_count :
    (words 0).length = 1 ∧ (words 1).length = 10 ∧
    (words 2).length = 55 ∧ (words 3).length = 220 ∧
    (words 4).length = 715 ∧ (words 5).length = 2002 ∧
    (words 6).length = 5005 := by
  decide +kernel

/-- Every exponent of the indicated degree appears in the lexicographic
enumeration, by repeatedly removing the least variable with positive
exponent. This is a mathematical enumeration-completeness proof. -/
theorem wordsFrom_complete (d lo : Nat) (e : Exponent)
    (hd : e.degree = d) (hlo : ∀ i : Transverse, i.val < lo → e i = 0) :
    ∃ w ∈ wordsFrom lo d, wordExponent w = e := by
  classical
  induction d generalizing lo e with
  | zero =>
    have he : e = 0 := (Finsupp.degree_eq_zero_iff e).mp hd
    exact ⟨[],by simp [wordsFrom],he.symm⟩
  | succ d ih =>
    have he : e ≠ 0 := by
      intro h
      simp [h] at hd
    have hs : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
    let i : Transverse := e.support.min' hs
    have hi : i ∈ e.support := Finset.min'_mem _ _
    have hi0 : e i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hil : lo ≤ i.val := by
      by_contra hn
      exact hi0 (hlo i (by omega))
    let f := e - Finsupp.single i 1
    have hle : Finsupp.single i 1 ≤ e := by
      intro j
      by_cases hj : j = i
      · subst j; simp [Finsupp.single_apply]; omega
      · simp [Finsupp.single_apply,hj,Ne.symm hj]
    have hsum : Finsupp.single i 1 + f = e := by
      rw [add_comm]
      exact tsub_add_cancel_of_le hle
    have hfd : f.degree = d := by
      have hh := congrArg Finsupp.degree hsum
      rw [map_add,Finsupp.degree_single,hd] at hh
      omega
    have hfl : ∀ j : Transverse, j.val < i.val → f j = 0 := by
      intro j hj
      have hj0 : e j = 0 := by
        by_contra hne
        have hmin := Finset.min'_le e.support j (Finsupp.mem_support_iff.mpr hne)
        change i.val ≤ j.val at hmin
        omega
      simp [f,Finsupp.tsub_apply,hj0]
    obtain ⟨w,hw,hwe⟩ := ih i.val f hfd hfl
    refine ⟨i::w,?_,by rw [wordExponent,hwe,hsum]⟩
    simp only [wordsFrom,List.mem_flatMap,List.mem_map]
    have hj : i.val-lo < 10-lo := by omega
    have hidx : lo+(i.val-lo)=i.val := by omega
    refine ⟨i.val-lo,List.mem_range.mpr hj,w,?_,?_⟩
    · rw [hidx]; exact hw
    · rw [hidx]
      congr 1
      apply Fin.ext
      simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

/-- All 5005 simplex nodes, in the same order as the original verifier. -/
def nodeWords : List (List Transverse) := wordsFrom 0 6

theorem nodeWords_length : nodeWords.length = 5005 :=
  words_count.2.2.2.2.2.2

abbrev NodeIndex := Fin 5005

def nodeWord (j : NodeIndex) : List Transverse :=
  nodeWords.get ⟨j.val,by rw [nodeWords_length]; exact j.isLt⟩

def node (j : NodeIndex) (i : Transverse) : Nat := (nodeWord j).count i

theorem nodeWord_length (j : NodeIndex) : (nodeWord j).length = 6 :=
  length_of_mem_wordsFrom (List.get_mem _ _)

theorem node_complete (e : Exponent) (he : e.degree = 6) :
    ∃ j : NodeIndex, ∀ i : Transverse, node j i = e i := by
  obtain ⟨w,hw,hwe⟩ := wordsFrom_complete 6 0 e he (fun i hi => (Nat.not_lt_zero _ hi).elim)
  have hw' : w ∈ nodeWords := hw
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hw'
  let k : NodeIndex := ⟨j.val,by rw [← nodeWords_length]; exact j.isLt⟩
  have hk : nodeWord k = w := hj
  refine ⟨k,fun i => ?_⟩
  rw [node,hk,← exponent_apply,hwe]

theorem node_sum (j : NodeIndex) : ∑ i : Transverse, node j i = 6 := by
  simp only [node,← exponent_apply,← Finsupp.degree_eq_sum,exponent_degree,nodeWord_length]

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.wordsFrom_complete
#print axioms Brent.Paper2.JetCertificate.node_complete
