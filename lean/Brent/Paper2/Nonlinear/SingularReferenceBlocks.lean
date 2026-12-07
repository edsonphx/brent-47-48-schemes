import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.ParityBlockAssembly

/-! Singular weighted physical reference blocks, before cubic specialization. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingularReferenceCubic
open PhysicalSource CubicBalance SourceAffineBinding SourceAlternating
open PhysicalReference (weightedZ)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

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
    -- Substitution may normalize g = g to True before the conditional.
    simpa only [if_true, if_pos rfl] using
      (show blockAt A g g = block A g from rfl)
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
      · change pf (block (weightedZ b) (1 : Fin 2)) ≠ 0
        exact fun hz => hp ((pfZ_common b u hd hc hr).trans hz)
    have hu : ∀ h : Fin 2, (block (weightedZ b) h).det≠0 := by
      intro h
      rw [hdet h]
      exact mul_ne_zero (hn h) (hn h)
    exact (even_unit_of_block_units (weightedZ b) (Z_even b u hd) hu) hfull
  fin_cases g
  · exact hp0
  · change pf (block (weightedZ b) (1 : Fin 2)) = 0
    exact (pfZ_common b u hd hc hr).symm.trans hp0


end Brent.Paper2.Nonlinear.Receiving.SingularReferenceCubic
