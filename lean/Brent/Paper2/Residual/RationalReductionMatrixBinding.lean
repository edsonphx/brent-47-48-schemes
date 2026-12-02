import Brent.Paper2.Residual.RationalReductionArithmetic

/-! Entrywise denominator-safe bindings compose through the matrix
operations used by the original cyclic derivative recurrence. -/
namespace Brent.Paper2.Residual.RationalReduction
open scoped BigOperators

variable {p : Nat} [Fact (Nat.Prime p)]

theorem matrix_add_binding {ι κ : Type*}
    (A B : Matrix ι κ Rat) (A' B' : Matrix ι κ (ZMod p))
    (hA : ∀ i j, good (p:=p) (A i j) ∧ red (p:=p) (A i j)=A' i j)
    (hB : ∀ i j, good (p:=p) (B i j) ∧ red (p:=p) (B i j)=B' i j) :
    ∀ i j, good (p:=p) ((A+B) i j) ∧ red (p:=p) ((A+B) i j)=(A'+B') i j := by
  intro i j
  refine ⟨good_add (hA i j).1 (hB i j).1, ?_⟩
  change red (p:=p) (A i j+B i j)=A' i j+B' i j
  rw [red_add (hA i j).1 (hB i j).1,(hA i j).2,(hB i j).2]

theorem matrix_mul_binding {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ Rat) (B : Matrix κ ν Rat)
    (A' : Matrix ι κ (ZMod p)) (B' : Matrix κ ν (ZMod p))
    (hA : ∀ i j, good (p:=p) (A i j) ∧ red (p:=p) (A i j)=A' i j)
    (hB : ∀ i j, good (p:=p) (B i j) ∧ red (p:=p) (B i j)=B' i j) :
    ∀ i j, good (p:=p) ((A*B) i j) ∧ red (p:=p) ((A*B) i j)=(A'*B') i j := by
  have hAg := fun i j => (hA i j).1
  have hBg := fun i j => (hB i j).1
  have hAm : A.map (red (p:=p))=A' := Matrix.ext fun i j => (hA i j).2
  have hBm : B.map (red (p:=p))=B' := Matrix.ext fun i j => (hB i j).2
  have hm := red_matrix_mul A B hAg hBg
  rw [hAm,hBm] at hm
  intro i j
  exact ⟨good_matrix_mul A B hAg hBg i j,congrFun (congrFun hm i) j⟩

theorem matrix_pow_binding {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Rat) (A' : Matrix ι ι (ZMod p))
    (hA : ∀ i j, good (p:=p) (A i j) ∧ red (p:=p) (A i j)=A' i j) (n : Nat) :
    ∀ i j, good (p:=p) ((A^n) i j) ∧ red (p:=p) ((A^n) i j)=(A'^n) i j := by
  have hAg := fun i j => (hA i j).1
  have hAm : A.map (red (p:=p))=A' := Matrix.ext fun i j => (hA i j).2
  have hm := red_matrix_pow A hAg n
  rw [hAm] at hm
  intro i j
  exact ⟨good_matrix_pow A hAg n i j,congrFun (congrFun hm i) j⟩

theorem matrix_sum_smul_binding {ι κ ν : Type*} [Fintype ν]
    (a : ν → Rat) (a' : ν → ZMod p)
    (A : ν → Matrix ι κ Rat) (A' : ν → Matrix ι κ (ZMod p))
    (ha : ∀ k, good (p:=p) (a k) ∧ red (p:=p) (a k)=a' k)
    (hA : ∀ k i j, good (p:=p) (A k i j) ∧ red (p:=p) (A k i j)=A' k i j) :
    ∀ i j, good (p:=p) ((∑ k, a k • A k) i j) ∧
      red (p:=p) ((∑ k, a k • A k) i j)=(∑ k, a' k • A' k) i j := by
  intro i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hg : ∀ k, good (p:=p) (a k*A k i j) :=
    fun k => good_mul (ha k).1 (hA k i j).1
  refine ⟨good_sum Finset.univ _ (fun k _ => hg k), ?_⟩
  rw [red_sum Finset.univ _ (fun k _ => hg k)]
  exact Finset.sum_congr rfl (fun k _ => by
    rw [red_mul (ha k).1 (hA k i j).1,(ha k).2,(hA k i j).2])

end Brent.Paper2.Residual.RationalReduction
