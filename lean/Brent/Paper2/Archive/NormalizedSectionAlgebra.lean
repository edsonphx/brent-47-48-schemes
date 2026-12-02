import Brent.Paper2.Archive.NormalizedSection
import Brent.Paper2.Archive.SparsePullback

/-! Algebraic soundness of the actual normalized section's common
denominator construction, including the term-by-term cancellations. -/
namespace Brent.Paper2.Archive.NormalizedSection
open SparseRat TransportCheck
open scoped BigOperators

noncomputable def factorProduct (xs : List Nat) : P 6 :=
  (xs.map (fun i => denote (dictionary.getD i []))).prod

theorem factorProduct_append (a b : List Nat) :
    factorProduct (a++b)=factorProduct a*factorProduct b := by
  simp [factorProduct,List.map_append,List.prod_append]

theorem expand_fold (p : Poly) (xs : List Nat) :
    denote (xs.foldl (fun p i => ActualTransport.normal (mul p (dictionary.getD i []))) p)=
      denote p*factorProduct xs := by
  induction xs generalizing p with
  | nil => simp [factorProduct]
  | cons i xs ih =>
    change denote (xs.foldl
      (fun p i => ActualTransport.normal (mul p (dictionary.getD i [])))
      (ActualTransport.normal (mul p (dictionary.getD i []))))=_
    rw [ih]
    simp only [ActualTransport.normal,denote_collapse,denote_sortTerms,denote_mul,
      factorProduct,List.map_cons,List.prod_cons]
    ring

theorem denote_expand (q : Rat) (xs : List Nat) :
    denote (expand q xs)=MvPolynomial.C q*factorProduct xs := by
  by_cases hq : q=0
  · simp [expand,hq]
  · rw [expand,if_neg hq,expand_fold]
    exact congrArg (fun p => p*factorProduct xs) (SparsePullback.denote_scalar q)

theorem term_num (s : Fin 16) (e : Equation) :
    denote (num (term s e))=denote (num (factor s 0 e.1))*
      denote (num (factor s 1 e.2.1))*denote (num (factor s 2 e.2.2)) := by
  simp only [num,term,denote_expand,map_mul,factorProduct_append]
  ring

theorem term_den (s : Fin 16) (e : Equation) :
    denote (den (term s e))=denote (den (factor s 0 e.1))*
      denote (den (factor s 1 e.2.1))*denote (den (factor s 2 e.2.2)) := by
  simp [den,term,denote_expand,factorProduct_append,mul_assoc]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem term_cancel_valid : ∀ s : Fin 16, ∀ e : Equation,
    let f := term s e
    f.scalar=0 ∨
      (f.denominator++ActualTransport.cancel (commonFactors++f.numerator) f.denominator).Perm
        (commonFactors++f.numerator) := by decide +kernel

theorem scaledTerm_binding (s : Fin 16) (e : Equation) :
    denote (den (term s e))*denote (scaledTerm s e)=
      denote commonDen*denote (num (term s e)) := by
  let f := term s e
  change denote (den f)*denote
    (expand f.scalar (ActualTransport.cancel (commonFactors++f.numerator) f.denominator))=
      denote (expand 1 commonFactors)*denote (num f)
  rcases term_cancel_valid s e with h|h
  · change f.scalar=0 at h
    simp [num,denote_expand,h]
  · have hp : factorProduct (f.denominator++
        ActualTransport.cancel (commonFactors++f.numerator) f.denominator)=
        factorProduct (commonFactors++f.numerator) :=
      (h.map (fun i => denote (dictionary.getD i []))).prod_eq
    rw [factorProduct_append,factorProduct_append] at hp
    simp only [num,den,denote_expand,map_one,one_mul]
    calc
      _ = MvPolynomial.C f.scalar*(factorProduct f.denominator*
          factorProduct (ActualTransport.cancel (commonFactors++f.numerator) f.denominator)) := by ring
      _ = _ := by rw [hp]; ring

variable {R : Type*} [CommRing R]

theorem section_eval (E : P 6 →+* R)
    (v : Fin 16 → Fin 3 → Fin 8 → R)
    (h : ∀ s m i, E (denote (den (factor s m i)))*v s m i=
      E (denote (num (factor s m i))))
    (hu : ∀ s m i, IsUnit (E (denote (den (factor s m i)))))
    (e : Equation) :
    E (denote (scaledTensor e))=E (denote commonDen)*
      ∑ s : Fin 16, v s 0 e.1*v s 1 e.2.1*v s 2 e.2.2 := by
  classical
  have ht (s : Fin 16) : E (denote (scaledTerm s e))=
      E (denote commonDen)*(v s 0 e.1*v s 1 e.2.1*v s 2 e.2.2) := by
    have hunit : IsUnit (E (denote (den (term s e)))) := by
      rw [term_den,map_mul,map_mul]
      exact (hu s 0 e.1).mul (hu s 1 e.2.1) |>.mul (hu s 2 e.2.2)
    apply hunit.mul_left_cancel
    have hb := congrArg E (scaledTerm_binding s e)
    simp only [map_mul,term_num,term_den] at hb
    rw [← h s 0 e.1,← h s 1 e.2.1,← h s 2 e.2.2] at hb
    rw [term_den,map_mul,map_mul]
    calc
      _ = _ := hb
      _ = _ := by ring
  simp only [scaledTensor,ActualTransport.normal,denote_collapse,denote_sortTerms,
    denote_sumFin,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => ht s)

end Brent.Paper2.Archive.NormalizedSection
