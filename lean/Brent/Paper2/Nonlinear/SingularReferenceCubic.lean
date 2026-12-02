import Brent.Paper2.Nonlinear.SingularReferenceBlocks
import Brent.Paper2.Nonlinear.CubicAdjugatePolarization
import Brent.Paper2.Nonlinear.ActualPureCubic
import Brent.Paper2.Nonlinear.ParityBlockAssembly
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Singular physical resolvents have vanishing cubic determinant directions.
The argument uses the original common Pfaffian and certified parity-block
inverses. The matrix Q itself is never inverted. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingularReferenceCubic
open PhysicalSource CubicBalance ActualCubic CubicHomogeneousPolarization
open ActualPureCubic ActualAffineInverse SourceAffineBinding SourceAlternating CubicAdjugatePolarization
open PhysicalReference (refU weightedZ)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]


theorem reference_direction_factor (b : GraphBase K) (l m c d : K) :
    c • (-refU b l)+d • refU b m=
      ((-c) • inv (Lfull b l)+d • inv (Lfull b m))*weightedZ b := by
  simp only [refU,cache_eq,Lfull,Matrix.add_mul,Matrix.smul_mul,
    neg_smul,smul_neg]

/-- Every original two-root direction has zero cubic polarization when Q
is singular. The reference Gram matrices retain their original unit proofs. -/
theorem mixed_polarization_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) (l m c d : K)
    (hl : (Lfull b l).det≠0) (hm : (Lfull b m).det≠0)
    (A : M8 (K:=K)) (g : Fin 2) :
    homogeneous (block A g) (block (c • (-refU b l)+d • refU b m) g)=0 := by
  have he : even ((-c) • inv (Lfull b l)+d • inv (Lfull b m)) :=
    even_add (even_smul _ (even_inv (L_even b l) hl))
      (even_smul _ (even_inv (L_even b m) hm))
  rw [reference_direction_factor,block_mul _ _ he]
  apply homogeneous_left_product_zero
  exact adjugate_zero_of_pf_zero _ (Z_block_skew b u hd hc hr g)
    (weighted_pf_zero b u hd hc hr hQ g)

/-- On the singular resolvent locus all four original homogeneous cubic
coefficients vanish, without a root equation or root-separation premise. -/
theorem chart_cubic_coefficients_zero (b : GraphBase K)
    (u : UnitOpen b.physical) (hd : (D b.physical 1).det≠0)
    (hc : cgDen b.physical≠0) (hr : b.r≠0) (hQ : (Q b).det=0)
    (l m : K) (hl : (Lfull b l).det≠0) (hm : (Lfull b m).det≠0) :
    (chartCoeff b l m).ccc=0 ∧ (chartCoeff b l m).ccd=0 ∧
      (chartCoeff b l m).cdd=0 ∧ (chartCoeff b l m).ddd=0 := by
  have h (c d : K) : ActualOddInfinity.top (chartCoeff b l m) c d=0 := by
    rw [actual_top,mixed_polarization_zero b u hd hc hr hQ l m c d hl hm _ 0,
      mixed_polarization_zero b u hd hc hr hQ l m c d hl hm _ 1,
      sub_self,mul_zero]
  have hc0 := h 1 0
  have hd0 := h 0 1
  have hp := h 1 1
  have hn := h 1 (-1)
  norm_num [ActualOddInfinity.top] at hc0 hd0 hp hn
  refine ⟨hc0,?_,?_,hd0⟩
  · linear_combination (hp-hn)/2-hd0
  · linear_combination (hp+hn)/2-hc0

end Brent.Paper2.Nonlinear.Receiving.SingularReferenceCubic
