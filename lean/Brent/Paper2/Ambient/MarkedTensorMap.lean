import Brent.Paper2.Ambient.MarkedMode0
import Brent.Paper2.Ambient.MarkedMode1
import Brent.Paper2.Ambient.MarkedMode2
import Brent.Paper2.Ambient.SliceIdeal

/-! The split tensor-product embedding, with the actual cyclic
mode convention. This establishes the fixed-base source identity
for arbitrary off-shell core tuples, not just for the mark. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding
open scoped BigOperators

variable {R : Type*} [CommRing R]

abbrev Small := Fin 8 × Fin 8 × Fin 8
abbrev Large := Fin 16 × Fin 16 × Fin 16

def tensorMap (A B C : Matrix (Fin 16) (Fin 8) R) : Matrix Large Small R :=
  fun i j => C i.1 j.2.2 * A i.2.1 j.1 * B i.2.2 j.2.1

def tensorLeft (A B C : Matrix (Fin 8) (Fin 16) R) : Matrix Small Large R :=
  fun j i => C j.2.2 i.1 * A j.1 i.2.1 * B j.2.1 i.2.2

theorem tensor_left_inverse
    (A B C : Matrix (Fin 16) (Fin 8) R)
    (a b c : Matrix (Fin 8) (Fin 16) R)
    (ha : a*A=1) (hb : b*B=1) (hc : c*C=1) :
    tensorLeft a b c * tensorMap A B C=1 := by
  ext i j
  calc
    _ = (b*B) i.2.1 j.2.1 * (a*A) i.1 j.1 * (c*C) i.2.2 j.2.2 := by
      -- Distribute in the order of the cyclic tensor indices.
      simp only [Matrix.mul_apply,tensorMap,tensorLeft,Fintype.sum_prod_type,
        Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by
      rw [ha,hb,hc]
      obtain ⟨i₁,i₂,i₃⟩ := i
      obtain ⟨j₁,j₂,j₃⟩ := j
      by_cases hi : i₁=j₁ <;> by_cases hj : i₂=j₂ <;> by_cases hk : i₃=j₃ <;>
        simp_all [Matrix.one_apply,Prod.ext_iff]

theorem tensor_marked_split :
    tensorLeft L0 L1 L2 * tensorMap E0 E1 E2=1 :=
  tensor_left_inverse E0 E1 E2 L0 L1 L2 left_inverse0 left_inverse1 left_inverse2

end Brent.Paper2.Ambient.MarkedEmbedding
