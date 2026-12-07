import Brent.Paper2.Archive.Ambient.NormalAnnihilation
import Brent.Census.Minors

/-! The two exact ranks give an actual linear normal complement.
The selected 1805 standard-coordinate vectors are transverse to
the 499-dimensional source because their projected images form
a nonsingular minor. This constructs the differential required
for the formal inverse-function theorem. -/
namespace Brent.Paper2.Archive.AmbientChart.Differential
open scoped BigOperators Matrix

noncomputable def normalRows : Fin 1805 → Fin 2304 :=
  Classical.choose (Census.Minors.exists_minor_ne_zero normalQ (n:=1805)
    (by rw [projected_rank]))

noncomputable def normalCols : Fin 1805 → Fin 4096 :=
  Classical.choose (Classical.choose_spec
    (Census.Minors.exists_minor_ne_zero normalQ (n:=1805) (by rw [projected_rank])))

theorem normal_minor : (normalQ.submatrix normalRows normalCols).det≠0 :=
  Classical.choose_spec (Classical.choose_spec
    (Census.Minors.exists_minor_ne_zero normalQ (n:=1805) (by rw [projected_rank])))

def standard (i j : Fin 2304) : Rat := if i=j then 1 else 0

noncomputable def complement : Matrix (Fin 1805) (Fin 2304) Rat :=
  fun i j => standard (normalRows i) j

theorem complement_projected :
    (complement*normalQ).submatrix id normalCols =
      normalQ.submatrix normalRows normalCols := by
  ext i j
  simp [complement,standard,Matrix.mul_apply,Matrix.submatrix_apply,
    ite_mul,Finset.sum_ite_eq']

noncomputable def fullDifferential : Matrix (Fin 499 ⊕ Fin 1805) (Fin 2304) Rat :=
  fun i => Sum.elim sourceQ complement i

theorem source_independent : LinearIndependent Rat sourceQ.row := by
  apply (linearIndependent_iff_card_eq_finrank_span).mpr
  rw [Set.finrank,← Matrix.rank_eq_finrank_span_row,source_rank,Fintype.card_fin]

/-- The full source-plus-normal matrix has trivial left kernel.
A dependence first projects to the nonsingular normal minor,
forcing every normal coefficient to zero. Source rank then
forces the remaining coefficients to zero. -/
theorem full_left_kernel (a : Fin 499 → Rat) (b : Fin 1805 → Rat)
    (h : sourceQ.vecMul a+complement.vecMul b=0) :
    a=0 ∧ b=0 := by
  have hmul : (sourceQ.vecMul a+complement.vecMul b) ᵥ* normalQ=0 := by
    rw [h,Matrix.zero_vecMul]
  rw [Matrix.add_vecMul,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,
    rational_annihilation,Matrix.vecMul_zero,zero_add] at hmul
  have hb : (normalQ.submatrix normalRows normalCols).transpose.mulVec b=0 := by
    rw [Matrix.mulVec_transpose,← complement_projected]
    calc
      _ = (b ᵥ* (complement*normalQ)) ∘ normalCols :=
        Matrix.submatrix_vecMul_equiv _ _ (Equiv.refl (Fin 1805)) _
      _ = 0 := by rw [hmul]; rfl
  have hdet : (normalQ.submatrix normalRows normalCols).transpose.det≠0 := by
    rw [Matrix.det_transpose]
    exact normal_minor
  have hb0 := Closure.mulVec_zero_of_unit_det _ (isUnit_iff_ne_zero.mpr hdet) b hb
  rw [hb0,Matrix.zero_vecMul,add_zero] at h
  refine ⟨?_,hb0⟩
  have hs : (∑ i, a i • sourceQ.row i)=0 := by
    funext j
    simpa [Matrix.vecMul,dotProduct,Matrix.row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun h j
  have ha := Fintype.linearIndependent_iff.mp source_independent a hs
  funext i
  exact ha i

end Brent.Paper2.Archive.AmbientChart.Differential
