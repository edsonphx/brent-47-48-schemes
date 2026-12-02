import Brent.Paper2.Nonlinear.Agent95MarkedDefect1
import Brent.Paper2.Nonlinear.Agent97SquareRows
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Agent 69. Trace/cyclic-column elimination for the actual marked
odd commutator. This replaces the inverse/interpolation certificate
by 28 entries of a degree-at-most-eight affine-pencil expression
(two affine factors and two four-block cofactors). The missing
divisibilities are not asserted. No vanishing follows from an anchor. -/
namespace Brent.Paper2.Nonlinear.Agent105MarkedDefectClosure
open scoped BigOperators
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeSpectralCoordinates (krylov)
open ActualReceiverCyclic (gen cyclic)
open ActualReceiverRemainder (M PM value iRef iRef_nonzero left left_nonzero ev
  ref_inverse ref_nonzero eval_dvd)
open ActualReceiverAffine (N cubic)
open ActualReceiverBlockCertificate (blockAdj blockAdj_map blockAdj_scaled
  referenceValue referenceValue_even referenceValue_balanced)
open Agent76FinalClosure (slice defect defect3_grade)
open Agent97SquareRows (clearedMatrix clearedMatrix_eval weight weight_nonzero q q_nonzero)
noncomputable section

section Trace
variable {F : Type*} [CommRing F]
local notation "Mat" => Matrix (Fin 8) (Fin 8) F

/-- All moments vanish for a commutator, not just its ordinary trace. -/
theorem trace_moment (G T : Mat) (n : Nat) :
    Matrix.trace (G^n*(G*T-T*G))=0 := by
  rw [Matrix.mul_sub,Matrix.trace_sub,sub_eq_zero]
  calc
    Matrix.trace (G^n*(G*T)) = Matrix.trace ((G^n*G)*T) := by rw [mul_assoc]
    _ = Matrix.trace ((G*G^n)*T) := by rw [((Commute.refl G).pow_left n).eq]
    _ = Matrix.trace (G*(G^n*T)) := by rw [mul_assoc]
    _ = Matrix.trace ((G^n*T)*G) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (G^n*(T*G)) := by rw [mul_assoc]

/-- A commutator supported in the zeroth column must vanish if the
zeroth row of the generator is cyclic. Unlike square-row recovery,
this uses neither commutation with the square nor a second cyclic
vector. It applies to the ordinary commutator itself. -/
theorem commute_of_other_columns (G T : Mat) (hu : IsUnit (krylov G))
    (hc : ∀ i j : Fin 8, j≠0 → (G*T-T*G) i j=0) :
    Commute G T := by
  let D := G*T-T*G
  have hz (n : Nat) (i j : Fin 8) (hj : j≠0) : (G^n*D) i j=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [show D k j=0 from hc k j hj,mul_zero]
  have hm (n : Nat) : (G^n*D) 0 0=0 := by
    have ht : Matrix.trace (G^n*D)=0 := trace_moment G T n
    have he : Matrix.trace (G^n*D)=(G^n*D) 0 0 := by
      unfold Matrix.trace
      apply Finset.sum_eq_single 0
      · intro i _ hi
        exact hz n i i hi
      · simp
    rw [he] at ht
    exact ht
  have hk : krylov G*D=0 := by
    ext i j
    change (G^i.val*D) 0 j=0
    by_cases hj : j=0
    · subst j
      exact hm i.val
    · exact hz i.val 0 j hj
  obtain ⟨U,hU⟩ := hu
  have h := congrArg (fun X : Mat => (↑U⁻¹ : Mat)*X) hk
  rw [← hU,← mul_assoc,Units.inv_mul,one_mul,mul_zero] at h
  exact sub_eq_zero.mp h

end Trace

/-- The exact physical polynomial, with the original left gauge
removed and the right reference denominator cleared by its
four-dimensional block cofactor. All extra factors are constant
in the affine pencil variable. -/
def normalizedPolynomial : PM :=
  (clearedMatrix 3*blockAdj (N 1))*left.map (Polynomial.C : K →+* Polynomial K)

def normalizedWeight : K := weight 3*q

theorem normalizedWeight_nonzero : normalizedWeight≠0 :=
  mul_ne_zero (weight_nonzero 3) q_nonzero

theorem normalizedPolynomial_eval :
    normalizedPolynomial.map ev=normalizedWeight • defect 3 := by
  have hc : (left.map (Polynomial.C : K →+* Polynomial K)).map ev=left := by
    ext i j
    simp [Matrix.map_apply,ev]
  rw [normalizedPolynomial,Matrix.map_mul,Matrix.map_mul,clearedMatrix_eval,
    blockAdj_map,hc]
  change ((weight 3 • (defect 3*iRef))*blockAdj referenceValue)*left=_
  rw [blockAdj_scaled _ referenceValue_even referenceValue_balanced ref_nonzero]
  change ((weight 3 • (defect 3*iRef))*(q • inv ((N 1).map ev)))*left=_
  rw [ref_inverse]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he : ((defect 3*iRef)*(inv iRef*inv left))*left=defect 3 := by
    calc
      _ = defect 3*(iRef*inv iRef)*(inv left*left) := by noncomm_ring
      _ = _ := by rw [inv_right _ iRef_nonzero,inv_left _ left_nonzero,mul_one,mul_one]
  rw [he] <;> rfl

/-- Only 28 scalar divisibilities: 12 in the upper even block and
16 in the lower even block. The off-block entries and the first
column of the upper block are not certificate inputs. -/
def Certificate : Prop :=
  ∀ i j : Fin 8, j≠0 → (i.val/4+j.val/4)%2=0 →
    cubic∣normalizedPolynomial i j

theorem commute_of_certificate (h : Certificate) :
    Commute gen (slice 3) := by
  apply commute_of_other_columns gen (slice 3) cyclic
  intro i j hj
  change defect 3 i j=0
  by_cases hg : (i.val/4+j.val/4)%2=0
  · have hv := eval_dvd _ (h i j hj hg)
    have he := congrFun (congrFun normalizedPolynomial_eval i) j
    change ev (normalizedPolynomial i j)=normalizedWeight*defect 3 i j at he
    rw [hv] at he
    exact (mul_eq_zero.mp he.symm).resolve_left normalizedWeight_nonzero
  · exact defect3_grade i j hg

section Marked
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentFinal
open Agent72MarkedOdd (B C defect1)
open Agent95MarkedDefect1 (G G_commutes_B defect1_exact cross_commutes_ZB)
local instance : DecidableEq FormalField := Classical.decEq _

/-- The direct polynomial certificate now supplies the precise D1
required by Agent95, without independent square or second-cross
hypotheses. The cyclicity used here is the original unweighted one. -/
theorem defect1_of_certificate (ha : Agent66Completion.SingleAxis)
    (h : Certificate) : defect1=0 := by
  have hz := cross_commutes_ZB
    (Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha))
  have hBC : Commute B C := commute_of_certificate h
  have hcyc : IsUnit (krylov B) := cyclic
  have hGC : Commute G C :=
    Agent65CyclicClosure.cyclic_centralizer_commutes B G C
      hcyc (G_commutes_B hz).symm hBC
  rw [defect1_exact hz,sub_eq_zero.mpr hGC.eq.symm,smul_zero]

theorem dimension_rank_of_certificate (ha : Agent66Completion.SingleAxis)
    (h : Certificate) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  Agent95MarkedDefect1.dimension_rank_of_single_axis_defect1 ha
    (defect1_of_certificate ha h)

end Marked
end
end Brent.Paper2.Nonlinear.Agent105MarkedDefectClosure
