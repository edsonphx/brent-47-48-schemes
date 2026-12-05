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

private theorem decoded_product_4_block0 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector4 (((0 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_4_block1 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector4 (((1 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_4_block2 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector4 (((2 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_4_block3 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector4 (((3 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

theorem decoded_product_4 :
    ∀ e : E48, evaluatedDense Decoded.vector4 e = 0 := by
  intro e
  obtain ⟨⟨a₁,a₂⟩,b,c⟩ := e
  fin_cases a₁
  · exact decoded_product_4_block0 a₂ b c
  · exact decoded_product_4_block1 a₂ b c
  · exact decoded_product_4_block2 a₂ b c
  · exact decoded_product_4_block3 a₂ b c

private theorem decoded_product_5_block0 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector5 (((0 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_5_block1 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector5 (((1 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_5_block2 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector5 (((2 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

private theorem decoded_product_5_block3 :
    ∀ a₂ : Vertex, ∀ b c : MatEntry,
      evaluatedDense Decoded.vector5 (((3 : Vertex), a₂), b, c) = 0 := by
  decide +kernel

theorem decoded_product_5 :
    ∀ e : E48, evaluatedDense Decoded.vector5 e = 0 := by
  intro e
  obtain ⟨⟨a₁,a₂⟩,b,c⟩ := e
  fin_cases a₁
  · exact decoded_product_5_block0 a₂ b c
  · exact decoded_product_5_block1 a₂ b c
  · exact decoded_product_5_block2 a₂ b c
  · exact decoded_product_5_block3 a₂ b c


end Brent.Paper2.ActualJacobianKernel
