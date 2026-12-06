import Brent.Paper2.Nonlinear.CrossRulingReferenceBlocks
import Mathlib.Data.Matrix.Basic

/-! Exact parity-block multiplication for the original rank-reference pair.

The constant products are verified on the unchanged eight-dimensional
reference tables. Matrix bilinearity then gives both complete affine
product identities, without any determinant or scalar polynomial expansion.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingProductBlocks

open CrossRuling CrossRulingReferenceBlocks

/-- Four constant product identities suffice for the two affine parameters. -/
theorem affine_product_blocks (A B C D : M 8) (g : Fin 2) (c d : F)
    (hAC : block (A*C) g=block A g*block C g)
    (hAD : block (A*D) g=block A g*block D g)
    (hBC : block (B*C) g=block B g*block C g)
    (hBD : block (B*D) g=block B g*block D g) :
    block ((A+c • B)*(C+d • D)) g=
      (block A g+c • block B g)*(block C g+d • block D g) := by
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    block_add,block_smul,hAC,hAD,hBC,hBD]

private theorem right_coefficients (g : Fin 2) :
    block (reference849.r*reference837.j0) g=
        block reference849.r g*block reference837.j0 g ∧
      block (reference849.r*reference837.j1) g=
        block reference849.r g*block reference837.j1 g ∧
      block (reference849.u*reference837.j0) g=
        block reference849.u g*block reference837.j0 g ∧
      block (reference849.u*reference837.j1) g=
        block reference849.u g*block reference837.j1 g := by
  fin_cases g <;> refine ⟨?_,?_,?_,?_⟩ <;> apply Matrix.ext <;> decide +kernel

private theorem left_coefficients (g : Fin 2) :
    block (reference837.r*reference849.j0) g=
        block reference837.r g*block reference849.j0 g ∧
      block (reference837.r*reference849.j1) g=
        block reference837.r g*block reference849.j1 g ∧
      block (reference837.u*reference849.j0) g=
        block reference837.u g*block reference849.j0 g ∧
      block (reference837.u*reference849.j1) g=
        block reference837.u g*block reference849.j1 g := by
  fin_cases g <;> refine ⟨?_,?_,?_,?_⟩ <;> apply Matrix.ext <;> decide +kernel

/-- The original right product, preserving the reference and parameter order. -/
theorem right_product_blocks (c d : F) (g : Fin 2) :
    block ((reference849.r+d • reference849.u)*
      (reference837.j0+c • reference837.j1)) g=
      (block reference849.r g+d • block reference849.u g)*
        (block reference837.j0 g+c • block reference837.j1 g) := by
  obtain ⟨h0,h1,h2,h3⟩ := right_coefficients g
  exact affine_product_blocks _ _ _ _ g d c h0 h1 h2 h3

/-- The opposite original product uses the same parity extraction. -/
theorem left_product_blocks (c d : F) (g : Fin 2) :
    block ((reference837.r+c • reference837.u)*
      (reference849.j0+d • reference849.j1)) g=
      (block reference837.r g+c • block reference837.u g)*
        (block reference849.j0 g+d • block reference849.j1 g) := by
  obtain ⟨h0,h1,h2,h3⟩ := left_coefficients g
  exact affine_product_blocks _ _ _ _ g c d h0 h1 h2 h3

end Brent.Paper2.Nonlinear.CrossRulingProductBlocks
