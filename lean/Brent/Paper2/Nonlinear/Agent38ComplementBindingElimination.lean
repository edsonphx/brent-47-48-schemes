import Brent.Paper2.Nonlinear.Agent38ComplementBindingClosed
import Brent.Paper2.Nonlinear.ActualGenericCrossClosure

/-! Recover the actual cross coefficients from the quadratic
evaluations. Only the two off-diagonal parity blocks are needed:
the diagonal blocks vanish by the existing physical parity theorem. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAffineBinding ActualMixedCubic
open ActualCrossReduction ActualGenericCrossRows
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem fixedGauge_block_zero_iff (b : GraphBase K) (M : M8 (K:=K))
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (g k : Fin 2) :
    blockAt (Om b.physical*(M*fixedGauge b)) g k=0 ↔ blockAt M g k=0 := by
  have hGe := gauge_even b hR hO
  have hOe := omega_even b.physical
  have hg := block_det_ne _ hGe (fixedGauge_unit b hR hO) k
  have ho := block_det_ne _ hOe hO g
  rw [blockAt_left_even _ _ hOe,blockAt_right_even _ _ hGe]
  constructor
  · intro hz
    calc
      blockAt M g k =
          inv (block (Om b.physical) g)*
            (block (Om b.physical) g*(blockAt M g k*block (fixedGauge b) k))*
            inv (block (fixedGauge b) k) := by
        rw [← mul_assoc (inv (block (Om b.physical) g)),
          inv_left _ ho,one_mul,mul_assoc,inv_right _ hg,mul_one]
      _ = 0 := by rw [hz,mul_zero,zero_mul]
  · intro hz
    rw [hz,zero_mul,mul_zero]

theorem nonzero_smul_matrix_iff (a : K) (M : M4 (K:=K)) (ha : a≠0) :
    a • M=0 ↔ M=0 := by
  constructor
  · intro hz
    ext i j
    have hh := congrArg (fun N : M4 (K:=K) => N i j) hz
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_left ha
  · intro hz
    rw [hz,smul_zero]

theorem actualCommonPoly_zero_iff_blocks {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    ((actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=0 ↔
      blockAt (leftMatrix b v l m h 0) g k=0) ∧
    ((actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=0 ↔
      blockAt (rightMatrix b v l m h 1) g k=0) := by
  obtain ⟨hl,hm⟩ := actualCommonPoly_both_closed o h g k hR hO he hq
  constructor
  · rw [hl,nonzero_smul_matrix_iff _ _ (actualAxisFactor_unit o g),
      fixedGauge_block_zero_iff b _ hR hO g k]
  · rw [hm,nonzero_smul_matrix_iff _ _ (actualAxisFactor_unit o.swapped g),
      fixedGauge_block_zero_iff b _ hR hO g k]

/-- Reconstruct a physical coefficient using only the two
off-diagonal blocks and the actual parity-zero theorem. -/
theorem coefficient_zero_of_offBlocks {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (h ch : Fin 2) (j : Fin 5)
    (hz : ∀ g : Fin 2, blockAt (coefficients b v l m h ch j) g
      (CrossPolynomialOperator.other g)=0) :
    coefficients b v l m h ch j=0 := by
  apply ActualDonorDivision.full_eq_of_blocks
  intro g k
  by_cases hEq : g=k
  · subst k
    ext i j'
    change coefficients b v l m h ch j
      (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j'.val))=0
    apply actual_diag_zero o h ch j
    fin_cases g <;> fin_cases i <;> fin_cases j' <;> decide
  · have hk : k=CrossPolynomialOperator.other g := by
      fin_cases g <;> fin_cases k <;> simp_all [CrossPolynomialOperator.other]
    rw [hk,hz g] <;> rfl

end

section Generic
open Agent27RankSource (K base firstRoot secondRoot)
open Agent34PhysicalUnits
local instance : DecidableEq K := Classical.decEq K

/-- The two omitted generic axes are exactly the two evaluations
of the actual common quadratics in each off-diagonal block. -/
theorem generic_axes_of_commonPoly
    (hz : ∀ h g : Fin 2,
      (actualCommonPoly base h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom firstRoot)=0 ∧
      (actualCommonPoly base h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom secondRoot)=0) :
    ActualGenericCrossClosure.axes := by
  have o := actual_openChart 0 0
  have hblock (h g : Fin 2) := actualCommonPoly_zero_iff_blocks o h g
    (CrossPolynomialOperator.other g) (receiver_reference 0) (omega_nonzero 0)
      ordered_etaDen_nonzero actual_ccd_nonzero
  constructor
  · intro h
    change leftMatrix base (orderedInput 0 0) firstRoot secondRoot h 0=0
    have hh : ∀ g : Fin 2,blockAt
        (coefficients base (orderedInput 0 0) firstRoot secondRoot h 0 0) g
          (CrossPolynomialOperator.other g)=0 := by
      intro g
      simpa only [coefficients,if_pos rfl] using (hblock h g).1.mp (hz h g).1
    exact coefficient_zero_of_offBlocks o h 0 0 hh
  · intro h
    change rightMatrix base (orderedInput 0 0) firstRoot secondRoot h 1=0
    have hh : ∀ g : Fin 2,blockAt
        (coefficients base (orderedInput 0 0) firstRoot secondRoot h 1 1) g
          (CrossPolynomialOperator.other g)=0 := by
      intro g
      simpa only [coefficients,if_neg (show (1 : Fin 2)≠0 by decide)] using
        (hblock h g).2.mp (hz h g).2
    exact coefficient_zero_of_offBlocks o h 1 1 hh

theorem generic_crossZeros_of_commonPoly
    (hz : ∀ h g : Fin 2,
      (actualCommonPoly base h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom firstRoot)=0 ∧
      (actualCommonPoly base h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom secondRoot)=0) :
    Agent33MarkedDescentChart.CrossZeros :=
  ActualGenericCrossClosure.crossZeros_of_axes (generic_axes_of_commonPoly hz)

end Generic
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
