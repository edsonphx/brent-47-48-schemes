import Brent.Paper2.Nonlinear.SkewDet

/-! Four-by-four Pfaffian adjugate, linear in the alternating
entries. Both left and right products are checked symbolically. -/
namespace Brent.Paper2.Nonlinear.PfaffianAdjugate
open SkewProduct
variable {R : Type*} [CommRing R]
abbrev M := Matrix (Fin 4) (Fin 4) R

def star (k : Fin 6 → R) : Fin 6 → R :=
  ![-k 5,k 4,-k 3,-k 2,k 1,-k 0]

def adj (k : Fin 6 → R) : M (R := R) := skew (star k)

theorem left (k : Fin 6 → R) :
    skew k*adj k=pf k • (1 : M (R := R)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,star,skew,pf,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem right (k : Fin 6 → R) :
    adj k*skew k=pf k • (1 : M (R := R)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,star,skew,pf,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem adj_add (k z : Fin 6 → R) (c : R) :
    adj (fun i => k i+c*z i)=adj k+c • adj z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,star,skew] <;> ring

theorem skew_add (k z : Fin 6 → R) (c : R) :
    skew (fun i => k i+c*z i)=skew k+c • skew z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew] <;> ring

/-- The affine numerator of the alternating inverse, with its
quadratic scalar denominator. This is the identity used in K2,K3. -/
theorem pencil_inverse (k z : Fin 6 → R) (c : R) :
    (skew k+c • skew z)*(adj k+c • adj z)=
      pf (fun i => k i+c*z i) • (1 : M (R := R)) := by
  rw [← skew_add,← adj_add,left]

end Brent.Paper2.Nonlinear.PfaffianAdjugate
