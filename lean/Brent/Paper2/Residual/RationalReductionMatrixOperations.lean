import Brent.Paper2.Residual.RationalReductionMatrixBinding
import Brent.Paper2.Residual.RationalReductionInverse
import Brent.Paper2.Residual.CertifiedInverse

/-! Compositional denominator-safe bindings for the original reference and
spectral coefficient formulas. Inverses are transported from an exact
left-inverse certificate for the prescribed reduced matrix. -/
namespace Brent.Paper2.Residual.RationalReduction
open scoped BigOperators

variable {p : Nat} [Fact (Nat.Prime p)]

def MatrixBinding {ι κ : Type*} (A : Matrix ι κ Rat)
    (B : Matrix ι κ (ZMod p)) : Prop :=
  ∀ i j, good (p:=p) (A i j) ∧ red (p:=p) (A i j)=B i j

theorem red_neg {a : Rat} (ha : good (p:=p) a) :
    red (p:=p) (-a)= -red (p:=p) a :=
  map_neg (reductionHom p) (⟨a,ha⟩ : goodSubring p)

namespace MatrixBinding
variable {ι κ ν : Type*}

theorem zero : MatrixBinding (0 : Matrix ι κ Rat) (0 : Matrix ι κ (ZMod p)) :=
  fun _ _ => ⟨good_zero,red_zero⟩

theorem one [DecidableEq ι] :
    MatrixBinding (1 : Matrix ι ι Rat) (1 : Matrix ι ι (ZMod p)) := by
  intro i j
  by_cases h : i=j
  · simpa only [Matrix.one_apply,if_pos h] using
      (And.intro (good_one (p:=p)) (red_one (p:=p)))
  · simpa only [Matrix.one_apply,if_neg h] using
      (And.intro (good_zero (p:=p)) (red_zero (p:=p)))

theorem add {A B : Matrix ι κ Rat} {A' B' : Matrix ι κ (ZMod p)}
    (hA : MatrixBinding A A') (hB : MatrixBinding B B') :
    MatrixBinding (A+B) (A'+B') :=
  matrix_add_binding A B A' B' hA hB

theorem neg {A : Matrix ι κ Rat} {A' : Matrix ι κ (ZMod p)}
    (hA : MatrixBinding A A') : MatrixBinding (-A) (-A') := by
  intro i j
  refine ⟨good_neg (hA i j).1,?_⟩
  change red (p:=p) (-A i j)= -A' i j
  rw [red_neg (hA i j).1,(hA i j).2]

theorem sub {A B : Matrix ι κ Rat} {A' B' : Matrix ι κ (ZMod p)}
    (hA : MatrixBinding A A') (hB : MatrixBinding B B') :
    MatrixBinding (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

theorem mul [Fintype κ] {A : Matrix ι κ Rat} {B : Matrix κ ν Rat}
    {A' : Matrix ι κ (ZMod p)} {B' : Matrix κ ν (ZMod p)}
    (hA : MatrixBinding A A') (hB : MatrixBinding B B') :
    MatrixBinding (A*B) (A'*B') :=
  matrix_mul_binding A B A' B' hA hB

theorem smul {a : Rat} {a' : ZMod p}
    {A : Matrix ι κ Rat} {A' : Matrix ι κ (ZMod p)}
    (ha : good (p:=p) a ∧ red (p:=p) a=a')
    (hA : MatrixBinding A A') :
    MatrixBinding (a • A) (a' • A') := by
  intro i j
  refine ⟨good_mul ha.1 (hA i j).1,?_⟩
  change red (p:=p) (a*A i j)=a'*A' i j
  rw [red_mul ha.1 (hA i j).1,ha.2,(hA i j).2]

theorem sum [Fintype ν] {A : ν → Matrix ι κ Rat}
    {A' : ν → Matrix ι κ (ZMod p)}
    (h : ∀ k, MatrixBinding (A k) (A' k)) :
    MatrixBinding (∑ k, A k) (∑ k, A' k) := by
  intro i j
  simp only [Matrix.sum_apply]
  refine ⟨good_sum Finset.univ _ (fun k _ => (h k i j).1),?_⟩
  rw [red_sum Finset.univ _ (fun k _ => (h k i j).1)]
  exact Finset.sum_congr rfl (fun k _ => (h k i j).2)

theorem ite {P : Prop} [Decidable P]
    {A B : Matrix ι κ Rat} {A' B' : Matrix ι κ (ZMod p)}
    (hA : MatrixBinding A A') (hB : MatrixBinding B B') :
    MatrixBinding (if P then A else B) (if P then A' else B') := by
  by_cases h : P
  · simpa only [if_pos h] using hA
  · simpa only [if_neg h] using hB

theorem submatrix {ι' κ' : Type*}
    {A : Matrix ι κ Rat} {A' : Matrix ι κ (ZMod p)}
    (hA : MatrixBinding A A') (r : ι' → ι) (c : κ' → κ) :
    MatrixBinding (A.submatrix r c) (A'.submatrix r c) :=
  fun i j => hA (r i) (c j)

theorem certified_inverse {n : Nat}
    {A : Matrix (Fin n) (Fin n) Rat}
    {B L : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : MatrixBinding A B) (hL : L*B=1) :
    MatrixBinding (InverseReplay.certified A) L := by
  have hdB : B.det≠0 := Matrix.det_ne_zero_of_left_inverse hL
  have hdA : A.det≠0 := det_nonzero_of_binding A B hA hdB
  have hi := matrix_inv_binding A B hA hdB
  have he : B⁻¹=L := Matrix.inv_eq_left_inv hL
  simpa only [InverseReplay.certified_eq_nonsing A hdA,he] using hi

end MatrixBinding
end Brent.Paper2.Residual.RationalReduction
