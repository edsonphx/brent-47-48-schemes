import Brent.Paper2.Nonlinear.EvenPencilPrincipalMinors

/-! A factored determinant defect for the original even source pencil.

The frame coordinates are kept separate from the diagonal graph coordinates.
This prevents the physical determinant certificate from expanding the full
six-variable source in each Laplace summand. Every identity is over the
original characteristic-zero field. -/
namespace Brent.Paper2.Nonlinear.EvenPencilParity

open PhysicalSource DonorPolynomial
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def weightedPencil (b : Base K) (x y : K) (v g : Fin 4 → K) : M4 (K := K) :=
  fun i j => v i*(x*smallH0 b i j+y*smallH1 b i j)-
    (if i=j then frameScale b*g i else 0)

theorem weightedPencil_eq (b : Base K) (x y : K) (v g : Fin 4 → K) :
    weightedPencil b x y v g =
      fun i j => v i*sourcePencil b x y i j-
        (if i=j then frameScale b*g i else 0) := rfl

/-- The diagonal-update expansion keeps each principal minor intact. -/
theorem weighted_diagonal_det (M : M4 (K := K)) (v d : Fin 4 → K) :
    ((fun i j => v i*M i j-(if i=j then d i else 0)) : M4 (K := K)).det =
      v 0*v 1*v 2*v 3*M.det-
      (d 0*v 1*v 2*v 3*principalTriple M 0+
        d 1*v 0*v 2*v 3*principalTriple M 1+
        d 2*v 0*v 1*v 3*principalTriple M 2+
        d 3*v 0*v 1*v 2*principalTriple M 3)+
      (d 0*d 1*v 2*v 3*SmallDet.principal2 M 2 3+
        d 0*d 2*v 1*v 3*SmallDet.principal2 M 1 3+
        d 0*d 3*v 1*v 2*SmallDet.principal2 M 1 2+
        d 1*d 2*v 0*v 3*SmallDet.principal2 M 0 3+
        d 1*d 3*v 0*v 2*SmallDet.principal2 M 0 2+
        d 2*d 3*v 0*v 1*SmallDet.principal2 M 0 1)-
      (d 0*d 1*d 2*v 3*M 3 3+d 0*d 1*d 3*v 2*M 2 2+
        d 0*d 2*d 3*v 1*M 1 1+d 1*d 2*d 3*v 0*M 0 0)+
      d 0*d 1*d 2*d 3 := by
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,SmallDet.principal2,principalTriple,
    Matrix.submatrix_apply,Fin.sum_univ_four,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

/-- The homogeneous graph quadric, with all row denominators cleared. -/
def rowQuadric (A T : K) (v g : Fin 4 → K) : K :=
  A*(T+1)*g 0*g 2*v 1*v 3+
  (A-T)*(g 0*g 3*v 1*v 2+g 1*g 2*v 0*v 3)-
  (T+1)*g 1*g 3*v 0*v 2

/-- The remaining scalar graph relation, before physical substitution. -/
def rowCubic (A T x y : K) (v g : Fin 4 → K) : K :=
  let P := firstAxis A T x y
  let Q := secondAxis A T x y
  let R := axisPolar A T x y
  let k := axisScale A T
  4*A*T*(P*Q^2*g 0*v 1*v 2*v 3+P^2*Q*g 1*v 0*v 2*v 3+
    k*x*y^2*g 2*v 0*v 1*v 3+k*x^2*y*g 3*v 0*v 1*v 2)+
  2*k*(P*Q*g 0*g 1*v 2*v 3+x*y*g 2*g 3*v 0*v 1)+
  2*A*(T+1)*(A*R+k*x*y)*g 0*g 2*v 1*v 3+
  2*T*(A-T)*R*g 0*g 3*v 1*v 2+
  2*A*(A-T)*R*g 1*g 2*v 0*v 3+
  2*(T+1)*(-T*R+k*x*y)*g 1*g 3*v 0*v 2+
  k*y*g 0*g 1*g 2*v 3+k*x*g 0*g 1*g 3*v 2+
  Q*g 0*g 2*g 3*v 1+P*g 1*g 2*g 3*v 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Exact separation of the frame variables in the determinant parity defect. -/
theorem determinant_defect (b : Base K) (x y : K) (v g : Fin 4 → K) :
    (weightedPencil b x y v g).det-(weightedPencil (PhysicalSource.flip b) x y v g).det =
      4*b.r*b.s*(frameScale b)^2*
        (frameScale b*rowCubic b.A b.T x y v g-
          2*frameCorrection b x y*rowQuadric b.A b.T v g) := by
  have h :
      (weightedPencil b x y v g).det-(weightedPencil (PhysicalSource.flip b) x y v g).det =
      -frameScale b*
        (g 0*v 1*v 2*v 3*(principalTriple (sourcePencil b x y) 0+
          principalTriple (sourcePencil (PhysicalSource.flip b) x y) 0)+
        g 1*v 0*v 2*v 3*(principalTriple (sourcePencil b x y) 1+
          principalTriple (sourcePencil (PhysicalSource.flip b) x y) 1)+
        g 2*v 0*v 1*v 3*(principalTriple (sourcePencil b x y) 2+
          principalTriple (sourcePencil (PhysicalSource.flip b) x y) 2)+
        g 3*v 0*v 1*v 2*(principalTriple (sourcePencil b x y) 3+
          principalTriple (sourcePencil (PhysicalSource.flip b) x y) 3))+
      (frameScale b)^2*
        (g 0*g 1*v 2*v 3*(SmallDet.principal2 (sourcePencil b x y) 2 3-
          SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 2 3)+
        g 0*g 2*v 1*v 3*(SmallDet.principal2 (sourcePencil b x y) 1 3-
          SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 1 3)+
        g 0*g 3*v 1*v 2*(SmallDet.principal2 (sourcePencil b x y) 1 2-
          SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 1 2)+
        g 1*g 2*v 0*v 3*(SmallDet.principal2 (sourcePencil b x y) 0 3-
          SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 0 3)+
        g 1*g 3*v 0*v 2*(SmallDet.principal2 (sourcePencil b x y) 0 2-
          SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 0 2)+
        g 2*g 3*v 0*v 1*(SmallDet.principal2 (sourcePencil b x y) 0 1-
          SmallDet.principal2 (sourcePencil (PhysicalSource.flip b) x y) 0 1))-
      (frameScale b)^3*
        (g 0*g 1*g 2*v 3*(sourcePencil b x y 3 3+sourcePencil (PhysicalSource.flip b) x y 3 3)+
        g 0*g 1*g 3*v 2*(sourcePencil b x y 2 2+sourcePencil (PhysicalSource.flip b) x y 2 2)+
        g 0*g 2*g 3*v 1*(sourcePencil b x y 1 1+sourcePencil (PhysicalSource.flip b) x y 1 1)+
        g 1*g 2*g 3*v 0*(sourcePencil b x y 0 0+sourcePencil (PhysicalSource.flip b) x y 0 0)) := by
    rw [weightedPencil_eq,weightedPencil_eq,weighted_diagonal_det,
      weighted_diagonal_det,frameScale_flip,sourcePencil_det_flip]
    ring
  rw [h,triple_sum_zero,triple_sum_one,triple_sum_two,triple_sum_three,
    pair_difference_zero_one,pair_difference_zero_two,pair_difference_zero_three,
    pair_difference_one_two,pair_difference_one_three,pair_difference_two_three,
    diagonal_sum,diagonal_sum,diagonal_sum,diagonal_sum]
  simp [rowCubic,rowQuadric]
  ring

theorem determinant_eq_of_rows (b : Base K) (x y : K) (v g : Fin 4 → K)
    (hq : rowQuadric b.A b.T v g=0) (hc : rowCubic b.A b.T x y v g=0) :
    (weightedPencil b x y v g).det=(weightedPencil (PhysicalSource.flip b) x y v g).det := by
  have h := determinant_defect b x y v g
  rw [hq,hc] at h
  apply sub_eq_zero.mp
  simpa using h

end Brent.Paper2.Nonlinear.EvenPencilParity
