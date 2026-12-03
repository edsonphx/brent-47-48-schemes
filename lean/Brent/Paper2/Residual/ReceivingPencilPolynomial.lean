import Brent.Paper2.Nonlinear.SmallDetCore

/-! The original receiving matrix pencil and its cubic, independently of
formal-source lifts. -/
namespace Brent.Paper2.Residual.RelativeReceivingRoot
open scoped BigOperators
open Nonlinear
noncomputable section

section Polynomial
variable {R : Type*} [CommRing R]
abbrev Mat (R : Type*) := Matrix (Fin 8) (Fin 8) R
def block4 (A : Mat R) (g : Fin 2) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => A (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))

def pencil (A B : Mat R) : Mat (Polynomial R) :=
  fun i j => Polynomial.C (A i j)+Polynomial.C (B i j)*Polynomial.X

def cubicPolynomial (A B : Mat R) : Polynomial R :=
  SmallDet.det4 (block4 (pencil A B) 0)-SmallDet.det4 (block4 (pencil A B) 1)

theorem map_det4 {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 4) (Fin 4) R) :
    f (SmallDet.det4 A)=SmallDet.det4 (A.map f) := by
  rw [SmallDet.det4_eq,SmallDet.det4_eq,RingHom.map_det,RingHom.mapMatrix_apply]

theorem map_cubicPolynomial {S : Type*} [CommRing S] (f : R →+* S)
    (A B : Mat R) :
    (cubicPolynomial A B).map f=cubicPolynomial (A.map f) (B.map f) := by
  change Polynomial.mapRingHom f (cubicPolynomial A B)=_
  rw [cubicPolynomial,map_sub,map_det4,map_det4,cubicPolynomial]
  congr 1 <;> apply congrArg SmallDet.det4 <;> apply Matrix.ext <;> intro i j <;>
    simp only [block4, pencil, Matrix.map_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]

theorem cubicPolynomial_eval (A B : Mat R) (v : R) :
    (cubicPolynomial A B).eval v=
      SmallDet.det4 (block4 (A+v • B) 0)-
      SmallDet.det4 (block4 (A+v • B) 1) := by
  change Polynomial.evalRingHom v (cubicPolynomial A B)=_
  rw [cubicPolynomial,map_sub,map_det4,map_det4]
  congr 1 <;> apply congrArg SmallDet.det4 <;> apply Matrix.ext <;> intro i j <;>
    simp only [block4, pencil, Matrix.map_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
end Polynomial

section Translation
variable {R : Type*} [CommRing R]

/-- Translation of the receiving coordinate translates the constant matrix
of the same affine pencil. -/
theorem cubicPolynomial_comp_shift (A B : Mat R) (x : R) :
    (cubicPolynomial A B).comp (Polynomial.X + Polynomial.C x) =
      cubicPolynomial (A + x • B) B := by
  change Polynomial.compRingHom (Polynomial.X + Polynomial.C x)
      (cubicPolynomial A B) = _
  rw [cubicPolynomial, map_sub, map_det4, map_det4, cubicPolynomial]
  congr 1 <;> apply congrArg SmallDet.det4 <;> apply Matrix.ext <;> intro i j <;>
    simp only [block4, pencil, Matrix.map_apply,
      Polynomial.coe_compRingHom_apply, Polynomial.C_comp, Polynomial.X_comp, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul] <;> ring

end Translation

end
end Brent.Paper2.Residual.RelativeReceivingRoot
