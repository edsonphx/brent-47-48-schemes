import Brent.Paper2.Nonlinear.ActualPureCubic
import Brent.Paper2.Nonlinear.ParityBlockAssembly
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Singular physical resolvents have vanishing cubic determinant directions.
The argument uses the original common Pfaffian and certified parity-block
inverses. The matrix Q itself is never inverted. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingularReferenceCubic
open PhysicalSource CubicBalance ActualCubic CubicHomogeneousPolarization
open ActualPureCubic ActualAffineInverse SourceAffineBinding SourceAlternating
open PhysicalReference (refU weightedZ)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The homogeneous cubic is the ordinary adjugate derivative, including
singular matrix directions. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem homogeneous_adjugate (A B : M4 (K:=K)) :
    homogeneous A B=Matrix.trace (B.adjugate*A) := by
  simp [homogeneous,coeff,rowDet,Matrix.trace,Matrix.mul_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix,← SmallDet.det3_eq,
    SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- Vanishing of the Pfaffian kills every adjugate entry. This follows
from the existing skew polarization formula tested against matrix units. -/
theorem adjugate_zero_of_pf_zero (Z : M4 (K:=K))
    (hz : Z.transpose= -Z) (hp : pf Z=0) : Z.adjugate=0 := by
  ext i j
  let E : M4 (K:=K) := fun r c => if r=j ∧ c=i then 1 else 0
  have h := homogeneous_skew E Z hz
  rw [hp,zero_mul,homogeneous_adjugate] at h
  fin_cases i <;> fin_cases j <;>
    simpa [E,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] using h

theorem homogeneous_left_product_zero (A C Z : M4 (K:=K))
    (hz : Z.adjugate=0) : homogeneous A (C*Z)=0 := by
  rw [homogeneous_adjugate,Matrix.adjugate_mul_distrib,hz,zero_mul,zero_mul]
  simp

theorem even_diagonal (A : M8 (K:=K)) (he : even A) :
    A=ParityBlockAssembly.diagonal (fun g => block A g) := by
  apply ParityBlockAssembly.ext_blocks
  intro g k
  change blockAt A g k=
    ParityBlockAssembly.extract
      (ParityBlockAssembly.diagonal (fun h => block A h)) g k
  rw [ParityBlockAssembly.diagonal,ParityBlockAssembly.extract_assemble]
  by_cases h : g=k
  · subst k
    simpa only [if_pos rfl]
  · rw [if_neg h]
    exact off_zero A he g k h

/-- Assemble the two certified block inverses before taking any determinant.
No eight-by-eight determinant expansion is needed. -/
theorem even_unit_of_block_units (A : M8 (K:=K)) (he : even A)
    (hu : ∀ g : Fin 2, (block A g).det≠0) : A.det≠0 := by
  let B := ParityBlockAssembly.diagonal (fun g => inv (block A g))
  have h : A*B=1 := by
    calc
      A*B=ParityBlockAssembly.diagonal (fun g => block A g)*B :=
        congrArg (fun M : M8 (K:=K) => M*B) (even_diagonal A he)
      _=ParityBlockAssembly.diagonal (fun g => block A g*inv (block A g)) :=
        ParityBlockAssembly.diagonal_mul _ _
      _=1 := by
        have hb : (fun g : Fin 2 => block A g*inv (block A g))=
            fun _ => (1 : M4 (K:=K)) :=
          funext (fun g => inv_right _ (hu g))
        rw [hb,ParityBlockAssembly.diagonal_one]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hd
  intro hz
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd

/-- The two original skew blocks have the same Pfaffian. A singular Q
therefore forces both Pfaffians to vanish, rather than just one of them. -/
theorem weighted_pf_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) (g : Fin 2) :
    pf (block (weightedZ b) g)=0 := by
  have hdet (h : Fin 2) :
      (block (weightedZ b) h).det=
        pf (block (weightedZ b) h)*pf (block (weightedZ b) h) := by
    let M := block (weightedZ b) h
    change M.det=pf M*pf M
    rw [← SmallDet.det4_eq]
    have e := SkewProduct.pfaffian_square (entries M)
    rwa [← skew_of_transpose M (Z_block_skew b u hd hc hr h)] at e
  have hfull : (weightedZ b).det=0 := by
    simp only [weightedZ,cache_eq,Matrix.det_mul,hQ,mul_zero,zero_mul]
  have hp0 : pf (block (weightedZ b) 0)=0 := by
    by_contra hp
    have hn (h : Fin 2) : pf (block (weightedZ b) h)≠0 := by
      fin_cases h
      · exact hp
      · rw [← pfZ_common b u hd hc hr]
        exact hp
    have hu : ∀ h : Fin 2, (block (weightedZ b) h).det≠0 := by
      intro h
      rw [hdet h]
      exact mul_ne_zero (hn h) (hn h)
    exact (even_unit_of_block_units (weightedZ b) (Z_even b u hd) hu) hfull
  fin_cases g
  · exact hp0
  · rw [← pfZ_common b u hd hc hr]
    exact hp0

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
