import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact integral products on two transverse rows, in four disjoint blocks per row.
Each kernel decision checks 4 * 16 * 16 = 1024 original equations. -/
namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem decoded_product_0_block0 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector0 (((0 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_0_block1 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector0 (((1 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_0_block2 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector0 (((2 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_0_block3 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector0 (((3 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

theorem decoded_product_0 :
    ∀ e : E48, evaluatedDense Decoded.vector0 e = 0 := by
  intro e
  obtain ⟨⟨a₁,a₂⟩,b,c⟩ := e
  fin_cases a₁
  · exact decoded_product_0_block0 a₂ b c
  · exact decoded_product_0_block1 a₂ b c
  · exact decoded_product_0_block2 a₂ b c
  · exact decoded_product_0_block3 a₂ b c

private theorem decoded_product_1_block0 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector1 (((0 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_1_block1 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector1 (((1 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_1_block2 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector1 (((2 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_1_block3 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector1 (((3 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

theorem decoded_product_1 :
    ∀ e : E48, evaluatedDense Decoded.vector1 e = 0 := by
  intro e
  obtain ⟨⟨a₁,a₂⟩,b,c⟩ := e
  fin_cases a₁
  · exact decoded_product_1_block0 a₂ b c
  · exact decoded_product_1_block1 a₂ b c
  · exact decoded_product_1_block2 a₂ b c
  · exact decoded_product_1_block3 a₂ b c


end Brent.Paper2.ActualJacobianKernel
