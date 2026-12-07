import Brent.Paper2.Nonlinear.SourceTangentWeightedData
import Brent.Paper2.Nonlinear.SourceTangentBoundaryWedgeData
import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! Compact outside vectors for the original odd receiving blocks.
Every source denominator is cancelled only under the original UnitOpen.
The archived eta denominator is absent from these vector identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentBoundaryWedge
open PhysicalSource SourceTangentAtZero EtaPolynomialFactorization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def seedAdj (b : Base K) : M4 (K := K) :=
  SourceTangentAtZero.adj
    (weightedDiagonal (flip b)*SkewProduct.skew (weightedEntries (flip b))*
      weightedDiagonal (flip b))

def left2 (b : Base K) : Fin 4 → K :=
  ![0,
    -(b.A+1)*(b.T-1)*b.w*(b.z+2),
    2*(b.A+1)*((b.T-1)*(b.r-b.T)*b.w*(b.z+2)+
      2*b.T*b.z*(b.z+1)*(b.r+1)),
    2*k b*(b.T-1)*b.w*(b.z+2)*(b.A-b.T*b.s)]

def left3 (b : Base K) : Fin 4 → K :=
  ![0,
    -(b.A+1)*(b.A+b.T)*(b.w+b.z)*(b.z+2),
    2*(b.A+1)*(b.A+b.T)*(b.w+b.z)*(b.z+2)*(b.r-b.T),
    2*k b*((b.A+b.T)*(b.A-b.T*b.s)*b.w*(b.z+2)+
      b.z*(b.A*j6 b+b.T*b.s*j5 b))]

def right2 (b : Base K) : Fin 4 → K :=
  ![0,
    4*b.T*b.z*(b.z+1)*b.s*b.r*(b.A+1)*(b.T-1),
    b.T*b.s*((b.r-1)*(b.T-1)*b.w*(b.z+2)+
      2*b.z*(b.z+1)*(b.T*b.r+1)),
    -b.r*(b.T-1)*b.w*(b.z+2)*(b.s+1)]

def right3 (b : Base K) : Fin 4 → K :=
  ![0,
    4*b.T*b.z*(b.z+1)*b.s*b.r*(b.A+1)*(b.A+b.T),
    b.T*b.s*(b.A+b.T)*(b.w+b.z)*(b.z+2)*(b.r-1),
    -b.r*((b.A+b.T)*(b.s+1)*b.w*(b.z+2)+
      b.z*(-b.s*j5 b+j6 b))]

theorem left2_binding (b : Base K) (u : UnitOpen b) (j : Fin 4) :
    (receiver b 2*seedAdj b) 0 j =
      (b.A*b.r*k b/(8*b.T*b.z*(b.z+1)))*left2 b j := by
  have hs := sourceDen_ne_zero b u
  fin_cases j <;>
    simp [receiver, pair, H, Hpoly, H0, H1, oddSign, columnSign,
      diag, Eprime, reflectScale, Eraw, seedAdj, weightedDiagonal,
      weightedEntries, SourceTangentAtZero.adj, PfaffianAdjugate.adj,
      PfaffianAdjugate.star, SkewProduct.skew, PhysicalSource.flip,
      flipT, left2, k, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  all_goals
    field_simp [u.A, u.T, u.A1, u.k, u.z, u.z1, u.z2, u.w, u.wz, u.G, hs] <;>
      (try simp only [sourceDen, k]) <;> ring

theorem left3_binding (b : Base K) (u : UnitOpen b) (j : Fin 4) :
    (receiver b 3*seedAdj b) 0 j =
      (b.r*k b/(8*b.T*b.z*(b.z+1)))*left3 b j := by
  have hs := sourceDen_ne_zero b u
  fin_cases j <;>
    simp [receiver, pair, H, Hpoly, H0, H1, oddSign, columnSign,
      diag, Eprime, reflectScale, Eraw, seedAdj, weightedDiagonal,
      weightedEntries, SourceTangentAtZero.adj, PfaffianAdjugate.adj,
      PfaffianAdjugate.star, SkewProduct.skew, PhysicalSource.flip,
      flipT, left3, j5, j6, k, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  all_goals
    field_simp [u.A, u.T, u.A1, u.k, u.z, u.z1, u.z2, u.w, u.wz, u.G, hs] <;>
      (try simp only [sourceDen, k]) <;> ring

theorem right2_binding (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    (omega (flip b)*receiver (flip b) 2) i 0 =
      (8*b.T*b.z*(b.z+1))⁻¹*right2 b i := by
  have hs := sourceDen_ne_zero b u
  have hd : sourceDen (flip b) = -sourceDen b := by
    simp [sourceDen, PhysicalSource.flip, k]
    ring
  have hH (h i j : Fin 4) :
      H (flip b) h i j = Hpoly (flip b) h i j / (-sourceDen b) := by
    unfold H
    rw [hd]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, receiver, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, hH]
  fin_cases i <;>
    simp [pair, Hpoly, H0, H1, oddSign, columnSign, omega,
      diag, Eprime, reflectScale, Eraw, PhysicalSource.flip,
      flipT, right2, k, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_succ]
  all_goals
    field_simp [u.A, u.T, u.A1, u.k, u.z, u.z1, u.z2, u.w, u.wz, u.G, hs] <;>
      (try simp only [sourceDen, k]) <;> ring

theorem right3_binding (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    (omega (flip b)*receiver (flip b) 3) i 0 =
      (8*b.A*b.T*b.z*(b.z+1))⁻¹*right3 b i := by
  have hs := sourceDen_ne_zero b u
  have hd : sourceDen (flip b) = -sourceDen b := by
    simp [sourceDen, PhysicalSource.flip, k]
    ring
  have hH (h i j : Fin 4) :
      H (flip b) h i j = Hpoly (flip b) h i j / (-sourceDen b) := by
    unfold H
    rw [hd]
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, receiver, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, hH]
  fin_cases i <;>
    simp [pair, Hpoly, H0, H1, oddSign, columnSign, omega,
      diag, Eprime, reflectScale, Eraw, PhysicalSource.flip,
      flipT, right3, j5, j6, k, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_succ]
  all_goals
    field_simp [u.A, u.T, u.A1, u.k, u.z, u.z1, u.z2, u.w, u.wz, u.G, hs] <;>
      (try simp only [sourceDen, k]) <;> ring

/-- The small polynomial wedge retains its scale even when r vanishes. -/
theorem vector_wedge (b : Base K) (i j : Fin 4) :
    wedgeScale b*(right3 b i*left2 b j-right2 b i*left3 b j) =
      (2*b.z*(b.z+1))*wedgeValue b i j := by
  fin_cases i <;> fin_cases j <;>
    simp [left2, left3, right2, right3, wedgeValue, cross23,
      cross32, q0, q1, q2, q3, j5, j6, j12, j13, k,
      Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Original receiver vectors contracted with the normalized weighted
Pfaffian adjugate give exactly the existing nine-entry boundary wedge. -/
theorem source_wedge (b : Base K) (u : UnitOpen b) (i j : Fin 4) :
    (omega (flip b)*receiver (flip b) 3) i 0*
        (receiver b 2*seedAdj b) 0 j -
      (omega (flip b)*receiver (flip b) 2) i 0*
        (receiver b 3*seedAdj b) 0 j = wedgeValue b i j := by
  rw [left2_binding b u, left3_binding b u,
    right2_binding b u, right3_binding b u]
  calc
    _ = (2*b.z*(b.z+1))⁻¹*
        (wedgeScale b*(right3 b i*left2 b j-right2 b i*left3 b j)) := by
      unfold wedgeScale
      field_simp [u.A, u.T, u.z, u.z1]
      ring
    _ = (2*b.z*(b.z+1))⁻¹*((2*b.z*(b.z+1))*wedgeValue b i j) := by
      rw [vector_wedge]
    _ = wedgeValue b i j := by
      field_simp [u.z, u.z1]

end Brent.Paper2.Nonlinear.Receiving.SourceTangentBoundaryWedge
