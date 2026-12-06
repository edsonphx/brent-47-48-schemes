import Brent.Paper2.Geometry.ActualJacobianRank.KernelRows
import Brent.Paper2.Geometry.ActualJacobianRank.Products0
import Brent.Paper2.Geometry.ActualJacobianRank.Products1
import Brent.Paper2.Geometry.ActualJacobianRank.Products2
import Brent.Paper2.Geometry.ActualJacobianRank.Products3
import Brent.Paper2.Geometry.ActualJacobianRank.Products4
import Brent.Paper2.TensorSlices.DPS

/-! The exact 151 integral kernel identities, independent of rank. -/
namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

/-- The sparse product contains exactly three summands per term.
This evaluates the full integral Jacobian, not its reduction. -/
def evaluated (i : Fin 151) (e : E48) : Int :=
  ∑ s : Fin 48,
    (dps48Int.v s e.2.1*dps48Int.w s e.2.2*row i (s,.u,e.1)+
     dps48Int.u s e.1*dps48Int.w s e.2.2*row i (s,.v,e.2.1)+
     dps48Int.u s e.1*dps48Int.v s e.2.1*row i (s,.w,e.2.2))

theorem sum_modes (f : Mode → Int) : (∑ m,f m)=f .u+f .v+f .w := by
  rw [show (Finset.univ : Finset Mode)={.u,.v,.w} by decide]
  simp [add_assoc]

theorem evaluated_eq (i : Fin 151) (e : E48) :
    (JInt*KInt.transpose) e i=evaluated i e := by
  classical
  rw [Matrix.mul_apply]
  change (∑ x : V48,JInt e x*row i x)=_
  change (∑ x : Fin 48 × (Mode × MatEntry),JInt e x*row i x)=_
  rw [Fintype.sum_prod_type]
  unfold evaluated
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type,sum_modes]
  simp [JInt,Decomposition.jacobianColumn_eq,ite_mul,Finset.sum_ite_eq',
    Finset.sum_ite_eq]

/-! Use the exact integral tensor identity for the 141 orbit directions.
Only the ten genuinely transverse directions require numerical Jacobian
evaluation. No modular zero check is used for the characteristic-zero product. -/

private theorem sum_ite_tensor (P : Prop) [Decidable P] (a b c : MatEntry) :
    (∑ s : Fin 48, if P then dps48Int.u s a * dps48Int.v s b * dps48Int.w s c else 0) =
      if P then 16 * matrixMultiplicationEntry Int a b c else 0 := by
  by_cases h : P
  · simp only [if_pos h]
    exact dps48Int_scaled_solves a b c
  · simp [h]

/-- The three vertex matrix-unit derivatives cancel on the exact scaled
matrix multiplication tensor, without evaluating the original factor table. -/
private theorem vertex_integral_kernel (g : Fin 3) (i j : Vertex) (a b c : MatEntry) :
    (∑ s : Fin 48,
      (dps48Int.v s b * dps48Int.w s c *
          dps48Int.vertexUnitCoefficient g i j s .u a.1 a.2 +
       dps48Int.u s a * dps48Int.w s c *
          dps48Int.vertexUnitCoefficient g i j s .v b.1 b.2 +
       dps48Int.u s a * dps48Int.v s b *
          dps48Int.vertexUnitCoefficient g i j s .w c.1 c.2)) = 0 := by
  fin_cases g
  · calc
      _ = (∑ s : Fin 48,
          (if a.1 = j then dps48Int.u s (i,a.2) * dps48Int.v s b * dps48Int.w s c else 0) -
          (if c.1 = i then dps48Int.u s a * dps48Int.v s b * dps48Int.w s (j,c.2) else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases ha : a.1 = j <;> by_cases hc : c.1 = i <;>
          simp [Decomposition.vertexUnitCoefficient, ha, hc] <;> ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_ite_tensor, sum_ite_tensor, sub_eq_zero]
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        rcases c with ⟨c₁,c₂⟩
        simp only [matrixMultiplicationEntry, Prod.fst, Prod.snd]
        split_ifs <;> simp_all <;> omega
  · calc
      _ = (∑ s : Fin 48,
          (if b.1 = j then dps48Int.u s a * dps48Int.v s (i,b.2) * dps48Int.w s c else 0) -
          (if a.2 = i then dps48Int.u s (a.1,j) * dps48Int.v s b * dps48Int.w s c else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hb : b.1 = j <;> by_cases ha : a.2 = i <;>
          simp [Decomposition.vertexUnitCoefficient, ha, hb] <;> ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_ite_tensor, sum_ite_tensor, sub_eq_zero]
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        rcases c with ⟨c₁,c₂⟩
        simp only [matrixMultiplicationEntry, Prod.fst, Prod.snd]
        split_ifs <;> simp_all <;> omega
  · calc
      _ = (∑ s : Fin 48,
          (if c.2 = j then dps48Int.u s a * dps48Int.v s b * dps48Int.w s (c.1,i) else 0) -
          (if b.2 = i then dps48Int.u s a * dps48Int.v s (b.1,j) * dps48Int.w s c else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hc : c.2 = j <;> by_cases hb : b.2 = i <;>
          simp [Decomposition.vertexUnitCoefficient, hb, hc] <;> ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_ite_tensor, sum_ite_tensor, sub_eq_zero]
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        rcases c with ⟨c₁,c₂⟩
        simp only [matrixMultiplicationEntry, Prod.fst, Prod.snd]
        split_ifs <;> simp_all <;> omega

/-- Every original integral orbit row is an exact kernel direction. Term
scalings cancel termwise; vertex directions use the original tensor identity. -/
theorem orbit_evaluated_zero (i : Fin 151) (hi : i.val < 141) (e : E48) :
    evaluated i e = 0 := by
  obtain ⟨a,b,c⟩ := e
  let g := Orbit.DPS48.directions ⟨i.val,hi⟩
  simp only [evaluated, row, dif_pos hi, Orbit.DPS48.rowInt]
  change (∑ s : Fin 48,
    (dps48Int.v s b * dps48Int.w s c * Orbit.coefficient dps48Int g (s,.u,a) +
     dps48Int.u s a * dps48Int.w s c * Orbit.coefficient dps48Int g (s,.v,b) +
     dps48Int.u s a * dps48Int.v s b * Orbit.coefficient dps48Int g (s,.w,c))) = 0
  by_cases hg : g.val < 48
  · simp only [Orbit.coefficient, if_pos hg]
    exact vertex_integral_kernel _ _ _ a b c
  · apply Finset.sum_eq_zero
    intro s _
    simp only [Orbit.coefficient, if_neg hg]
    ring


section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- All ten cached rows are first identified with the original decoder. -/
theorem dense_evaluated_zero (i : Fin 10) : ∀ e : E48, evaluatedDense (dense i) e = 0 := by
  fin_cases i
  · change ∀ e : E48, evaluatedDense (dense (0 : Fin 10)) e = 0
    rw [decoded_binding_0]
    exact decoded_product_0
  · change ∀ e : E48, evaluatedDense (dense (1 : Fin 10)) e = 0
    rw [decoded_binding_1]
    exact decoded_product_1
  · change ∀ e : E48, evaluatedDense (dense (2 : Fin 10)) e = 0
    rw [decoded_binding_2]
    exact decoded_product_2
  · change ∀ e : E48, evaluatedDense (dense (3 : Fin 10)) e = 0
    rw [decoded_binding_3]
    exact decoded_product_3
  · change ∀ e : E48, evaluatedDense (dense (4 : Fin 10)) e = 0
    rw [decoded_binding_4]
    exact decoded_product_4
  · change ∀ e : E48, evaluatedDense (dense (5 : Fin 10)) e = 0
    rw [decoded_binding_5]
    exact decoded_product_5
  · change ∀ e : E48, evaluatedDense (dense (6 : Fin 10)) e = 0
    rw [decoded_binding_6]
    exact decoded_product_6
  · change ∀ e : E48, evaluatedDense (dense (7 : Fin 10)) e = 0
    rw [decoded_binding_7]
    exact decoded_product_7
  · change ∀ e : E48, evaluatedDense (dense (8 : Fin 10)) e = 0
    rw [decoded_binding_8]
    exact decoded_product_8
  · change ∀ e : E48, evaluatedDense (dense (9 : Fin 10)) e = 0
    rw [decoded_binding_9]
    exact decoded_product_9

end

theorem exact_checks : ∀ i : Fin 151,∀ e : E48,evaluated i e=0 := by
  intro i e
  by_cases hi : i.val < 141
  · exact orbit_evaluated_zero i hi e
  · let j : Fin 10 := ⟨i.val - 141, by omega⟩
    have h : evaluated i e = evaluatedDense (dense j) e := by
      simp only [evaluated, row, dif_neg hi, transverse, evaluatedDense, j]
    exact h.trans (dense_evaluated_zero j e)

theorem kernel_product : JInt*KInt.transpose=0 := by
  ext e i
  exact (evaluated_eq i e).trans (exact_checks i e)

end Brent.Paper2.ActualJacobianKernel
