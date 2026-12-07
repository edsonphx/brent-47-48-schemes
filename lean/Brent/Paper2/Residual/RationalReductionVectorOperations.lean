import Brent.Paper2.Residual.RationalReductionMatrixOperations

/-! Denominator-safe vector bindings and matrix-vector products. -/
namespace Brent.Paper2.Residual.RationalReduction
open scoped BigOperators
variable {p : Nat} [Fact (Nat.Prime p)]

def VectorBinding {ι : Type*} (v : ι → Rat) (w : ι → ZMod p) : Prop :=
  ∀ i, good (p:=p) (v i) ∧ red (p:=p) (v i)=w i

namespace VectorBinding
variable {ι κ : Type*}

theorem add {v u : ι → Rat} {w z : ι → ZMod p}
    (hv : VectorBinding v w) (hu : VectorBinding u z) :
    VectorBinding (v+u) (w+z) := by
  intro i
  refine ⟨good_add (hv i).1 (hu i).1,?_⟩
  change red (p:=p) (v i+u i)=w i+z i
  rw [red_add (hv i).1 (hu i).1,(hv i).2,(hu i).2]

theorem neg {v : ι → Rat} {w : ι → ZMod p}
    (hv : VectorBinding v w) : VectorBinding (-v) (-w) := by
  intro i
  refine ⟨good_neg (hv i).1,?_⟩
  change red (p:=p) (-v i)= -w i
  rw [red_neg (hv i).1,(hv i).2]

theorem sub {v u : ι → Rat} {w z : ι → ZMod p}
    (hv : VectorBinding v w) (hu : VectorBinding u z) :
    VectorBinding (v-u) (w-z) := by
  simpa only [sub_eq_add_neg] using hv.add hu.neg

theorem restrict {v : ι → Rat} {w : ι → ZMod p}
    (hv : VectorBinding v w) (f : κ → ι) :
    VectorBinding (fun i => v (f i)) (fun i => w (f i)) :=
  fun i => hv (f i)

end VectorBinding

theorem MatrixBinding.mulVec {ι κ : Type*} [Fintype κ]
    {A : Matrix ι κ Rat} {B : Matrix ι κ (ZMod p)}
    {v : κ → Rat} {w : κ → ZMod p}
    (hA : MatrixBinding A B) (hv : VectorBinding v w) :
    VectorBinding (A.mulVec v) (B.mulVec w) := by
  intro i
  change good (p:=p) (∑ j : κ,A i j*v j) ∧
    red (p:=p) (∑ j : κ,A i j*v j)=∑ j : κ,B i j*w j
  have hg (j : κ) : good (p:=p) (A i j*v j) :=
    good_mul (hA i j).1 (hv j).1
  refine ⟨good_sum Finset.univ _ (fun j _ => hg j),?_⟩
  rw [red_sum Finset.univ _ (fun j _ => hg j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [red_mul (hA i j).1 (hv j).1,(hA i j).2,(hv j).2]

end Brent.Paper2.Residual.RationalReduction
