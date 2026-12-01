import Brent.Paper2.Nonlinear.DonorAlgebra

/-! Three actual homogeneous donor determinants. The columns are
the cleared columns of the cyclic-vector test in the residual
closure audit: P1 e2, P0 e2, P0 adj(P1) P0 e2, and P_h adj(P1')
P_k' e2. Unlike an anchor rank computation, these identities are
polynomial identities in the six independent physical variables.

The existing DonorPolynomial reduced matrices and adjugate words
are used without a new fitted donor model. -/
namespace Brent.Paper2.Nonlinear.DonorWordSpan
open scoped BigOperators
open PhysicalSource DonorPolynomial
open Spectral.CanonicalTargets (adj4 adj4_eq)
variable {K : Type*} [Field K] [CharZero K]

def col2 (M : M4 (K:=K)) : Fin 4 → K := fun i => M i 2

def columns (p q x y : Fin 4 → K) : M4 :=
  fun i j => ![p i,q i,x i,y i] j

def p (b : Base K) := col2 (P b 1)
def q (b : Base K) := col2 (P b 0)
def x (b : Base K) := col2 (word b 0 0)
def y (b : Base K) (h k : Fin 4) := col2 (word b h k)

def cleared (b : Base K) (h k : Fin 4) : M4 :=
  columns (p b) (q b) (x b) (y b h k)

-- The first two coordinates of the reference column vanish
-- identically. This reduces the determinant expansion before
-- polynomial normalization.
theorem p0 (b : Base K) : p b 0=0 := by
  simp [p,col2,P,smallH,smallH1]
theorem p1 (b : Base K) : p b 1=0 := by
  simp [p,col2,P,smallH,smallH1]

theorem projected_det (p q x y : Fin 4 → K)
    (h0 : p 0=0) (h1 : p 1=0) :
    (columns p q x y).det =
      -(q 0*(p 3*x 2-p 2*x 3)-x 0*(p 3*q 2-p 2*q 3))*y 1
      +(q 1*(p 3*x 2-p 2*x 3)-x 1*(p 3*q 2-p 2*q 3))*y 0
      +(q 0*x 1-q 1*x 0)*(p 3*y 2-p 2*y 3) := by
  rw [← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,columns,h0,h1,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

-- For each of the three words, normalize the exact characteristic-zero
-- polynomial. The tactic operates on the polynomial expression, not
-- on a finite collection of numerical evaluations.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared22 (b : Base K) : (cleared b 2 2).det=0 := by
  rw [cleared,projected_det _ _ _ _ (p0 b) (p1 b)]
  simp [p,q,x,y,col2,word,next,P,rowWeight,smallH,smallH0,smallH1,
    graphPoly,flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
    Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared23 (b : Base K) : (cleared b 2 3).det=0 := by
  rw [cleared,projected_det _ _ _ _ (p0 b) (p1 b)]
  simp [p,q,x,y,col2,word,next,P,rowWeight,smallH,smallH0,smallH1,
    graphPoly,flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
    Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared33 (b : Base K) : (cleared b 3 3).det=0 := by
  rw [cleared,projected_det _ _ _ _ (p0 b) (p1 b)]
  simp [p,q,x,y,col2,word,next,P,rowWeight,smallH,smallH0,smallH1,
    graphPoly,flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
    Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem cleared_odd (b : Base K) (h k : Fin 4)
    (hh : 2≤h.val) (hk : 2≤k.val) : (cleared b h k).det=0 := by
  fin_cases h <;> fin_cases k <;> try omega
  · exact cleared22 b
  · exact cleared23 b
  · have he := word23 b
    simpa [cleared,y,he] using cleared23 b
  · exact cleared33 b

end Brent.Paper2.Nonlinear.DonorWordSpan
