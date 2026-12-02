import Brent.Paper2.Nonlinear.DonorPolynomialBinding
import Brent.Paper2.Spectral.CanonicalTargets

/-! Exact donor cofactor words over the independently checked reduced
physical binding. The original word identities and reference remain unchanged. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial
open PhysicalSource
open scoped BigOperators
open Spectral.CanonicalTargets (adj4 adj4_eq)
variable {K : Type*} [Field K] [CharZero K]

def next (b : Base K) (h : Fin 4) : Base K :=
  if h.val<2 then b else flip b

def word (b : Base K) (h k : Fin 4) : M4 (K := K) :=
  P b h*adj4 (P (next b h) 1)*P (next b h) k

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The two even reference determinant polynomials are identical.
The cleared identities below therefore use the same determinant,
rather than multiplying by an additional quartic in each chart. -/
theorem det_equal (b : Base K) : (P b 1).det=(P (flip b) 1).det := by
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,P,rowWeight,smallH,smallH1,
    graphPoly,flip,G,G0,k,W,L,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Independent exact mixed-parity adjugate word (0,2). -/
theorem word02 (b : Base K) : word b 0 2=word b 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [word,next,P,rowWeight,smallH,smallH0,smallH1,graphPoly,
      flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
      Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Independent exact mixed-parity adjugate word (0,3). -/
theorem word03 (b : Base K) : word b 0 3=word b 3 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [word,next,P,rowWeight,smallH,smallH0,smallH1,graphPoly,
      flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
      Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Independent exact odd--odd adjugate word (2,3). -/
theorem word23 (b : Base K) : word b 2 3=word b 3 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [word,next,P,rowWeight,smallH,smallH0,smallH1,graphPoly,
      flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
      Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem det_next (b : Base K) (h : Fin 4) :
    (P (next b h) 1).det=(P b 1).det := by
  unfold next
  split
  · rfl
  · exact (det_equal b).symm

theorem word_reference (b : Base K) (h : Fin 4) :
    word b 1 h=word b h 1 := by
  change P b 1*adj4 (P b 1)*P b h=
    P b h*adj4 (P (next b h) 1)*P (next b h) 1
  calc
    _ = (P b 1).det • P b h := by
      rw [adj4_eq,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
    _ = _ := by
      rw [mul_assoc,adj4_eq,Matrix.adjugate_mul,Matrix.mul_smul,
        Matrix.mul_one,det_next]

theorem word_commutes (b : Base K) (h k : Fin 4) :
    word b h k=word b k h := by
  fin_cases h <;> fin_cases k <;>
    first
    | rfl
    | exact word_reference b _
    | exact (word_reference b _).symm
    | exact word02 b
    | exact (word02 b).symm
    | exact word03 b
    | exact (word03 b).symm
    | exact word23 b
    | exact (word23 b).symm

end Brent.Paper2.Nonlinear.DonorPolynomial
