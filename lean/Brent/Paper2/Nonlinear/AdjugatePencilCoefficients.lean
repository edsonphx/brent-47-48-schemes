import Brent.Paper2.Nonlinear.SmallDet
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Module

/-! Exact coefficients of a four-by-four adjugate pencil. The original
cofactor formulas are retained, and gauge transport follows from ordinary
adjugate multiplicativity by extracting formal polynomial coefficients. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
open scoped BigOperators
variable {K : Type*} [CommRing K]
local notation "M4" => Matrix (Fin 4) (Fin 4) K

def adj4 (A : M4) : M4 :=
  fun i j => (-1)^(i.val+j.val)*SmallDet.det3 (A.submatrix j.succAbove i.succAbove)

theorem adj4_eq_adjugate (A : M4) : adj4 A=A.adjugate := by
  ext i j
  simp only [adj4,Matrix.adjugate_fin_succ_eq_det_submatrix,
    SmallDet.det3_eq,Nat.add_comm]

theorem adj4_right (A : M4) : A*adj4 A=A.det • (1 : M4) := by
  rw [adj4_eq_adjugate,Matrix.mul_adjugate]

def row (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3 → Bool) :
    Matrix (Fin 3) (Fin 3) K := fun i j => if r i then B i j else A i j

def minorCoeff (A B : Matrix (Fin 3) (Fin 3) K) (i : Fin 4) : K :=
  ![SmallDet.det3 A,
    SmallDet.det3 (row A B ![true,false,false])+
      SmallDet.det3 (row A B ![false,true,false])+
      SmallDet.det3 (row A B ![false,false,true]),
    SmallDet.det3 (row A B ![true,true,false])+
      SmallDet.det3 (row A B ![true,false,true])+
      SmallDet.det3 (row A B ![false,true,true]),
    SmallDet.det3 B] i

theorem minor_expansion (A B : Matrix (Fin 3) (Fin 3) K) (x : K) :
    SmallDet.det3 (A+x • B)=∑ i : Fin 4, minorCoeff A B i*x^i.val := by
  simp [minorCoeff,row,SmallDet.det3,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_succ] <;> ring

def adjCoeff (A B : M4) (i : Fin 4) : M4 :=
  fun j k => (-1)^(j.val+k.val)*
    minorCoeff (A.submatrix k.succAbove j.succAbove)
      (B.submatrix k.succAbove j.succAbove) i

theorem adj_expand (A B : M4) (x : K) :
    adj4 (A+x • B)=∑ i : Fin 4,x^i.val • adjCoeff A B i := by
  ext j k
  have h := minor_expansion (A.submatrix k.succAbove j.succAbove)
    (B.submatrix k.succAbove j.succAbove) x
  change (-1)^(j.val+k.val)*
    SmallDet.det3 (A.submatrix k.succAbove j.succAbove+
      x • B.submatrix k.succAbove j.succAbove)=_
  rw [h,Finset.mul_sum]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,adjCoeff]
  apply Finset.sum_congr rfl
  intro i _
  ring

section Map
variable {S : Type*} [CommRing S]

theorem map_adj4 (f : K →+* S) (A : M4) :
    (adj4 A).map f=adj4 (A.map f) := by
  simpa only [adj4_eq_adjugate,RingHom.mapMatrix_apply] using f.map_adjugate A

theorem map_minorCoeff (f : K →+* S)
    (A B : Matrix (Fin 3) (Fin 3) K) (i : Fin 4) :
    f (minorCoeff A B i)=minorCoeff (A.map f) (B.map f) i := by
  fin_cases i <;> simp [minorCoeff,row,SmallDet.det3,Matrix.map_apply]

theorem map_adjCoeff (f : K →+* S) (A B : M4) (i : Fin 4) :
    (adjCoeff A B i).map f=adjCoeff (A.map f) (B.map f) i := by
  ext j k
  simp only [adjCoeff,Matrix.map_apply,map_mul,map_pow,map_neg,map_one]
  rw [map_minorCoeff]
  rfl

private theorem map_smul_ring (f : K →+* S) (a : K) (A : M4) :
    (a • A).map f=f a • A.map f := by
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

end Map

/-- The explicit minor coefficient is the corresponding formal
coefficient of the adjugate over the polynomial ring. -/
theorem adjCoeff_as_coefficient (A B : M4) (i : Fin 4) :
    adjCoeff A B i=
      (adj4 (A.map (Polynomial.C : K →+* Polynomial K)+
        (Polynomial.X : Polynomial K) • B.map Polynomial.C)).map
        (fun p : Polynomial K => p.coeff i.val) := by
  rw [adj_expand]
  ext j k
  simp only [← map_adjCoeff (Polynomial.C : K →+* Polynomial K) A B,
    Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Polynomial.finset_sum_coeff,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow]
  simp [Fin.val_inj,ite_mul]

/-- Adjugates transform under arbitrary row and column matrices;
these matrices may be singular. -/
theorem adj4_gauge (a : K) (D E A : M4) :
    adj4 (a • (D*A*E))=a^3 • (adj4 E*adj4 A*adj4 D) := by
  simp only [adj4_eq_adjugate,Matrix.adjugate_smul,
    Matrix.adjugate_mul_distrib,Fintype.card_fin,mul_assoc]

end Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
