import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic.Ring

/-! Spectral transfer from the full determinant pencil over an arbitrary
commutative ring. The pencil determines the reference determinant,
and a regular affine scalar supplies all cancellation used below. -/
namespace Brent.Paper2.Nonlinear.CrossSpectralPencil
open scoped BigOperators

variable {R : Type*} [CommRing R]
abbrev M4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

noncomputable def pencil (H B : M4 R) : M4 (Polynomial R) :=
  (Polynomial.X : Polynomial R) • H.map (Polynomial.C : R →+* Polynomial R)-B.map (Polynomial.C : R →+* Polynomial R)

/-- Exact scalar-rescaled characteristic matrix; no inverse in
the polynomial ring and no assumptions about its zero divisors. -/
theorem pencil_mul (H B J : M4 R) (q : R)
    (h : H*J=q • (1 : M4 R)) :
    pencil H B * J.map (Polynomial.C : R →+* Polynomial R) =
      (Polynomial.X : Polynomial R) • (Polynomial.C q • (1 : M4 (Polynomial R)))-
        (B*J).map (Polynomial.C : R →+* Polynomial R) := by
  rw [pencil,Matrix.sub_mul,Matrix.smul_mul,← Matrix.map_mul,← Matrix.map_mul,h]
  congr 1
  ext i j
  by_cases hij : i=j <;>
    simp [Matrix.map_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,hij]

theorem pencil_mul_char (H B J : M4 R) (q : R)
    (h : H*J=q • (1 : M4 R)) :
    pencil H B * J.map (Polynomial.C : R →+* Polynomial R) =
      (B*J).charmatrix.map (Polynomial.eval₂RingHom Polynomial.C
        (Polynomial.C q*Polynomial.X)) := by
  rw [pencil_mul H B J q h]
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;>
    simp only [Matrix.charmatrix_apply,Matrix.map_apply,Matrix.diagonal_apply,
      Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hij,
      if_true,if_false,mul_one,mul_zero,zero_sub,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_sub,Polynomial.eval₂_neg,
      Polynomial.eval₂_zero,Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.X_mul_C]

/-- The determinant of the right-hand side is the characteristic
polynomial with X replaced by qX. No divisions occur. -/
theorem determinant_transport (H B J : M4 R) (q : R)
    (h : H*J=q • (1 : M4 R)) :
    (pencil H B).det*Polynomial.C J.det =
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C q*Polynomial.X)
        (B*J).charpoly := by
  have e := congrArg Matrix.det (pencil_mul_char H B J q h)
  rw [Matrix.det_mul] at e
  simpa only [← RingHom.mapMatrix_apply,← RingHom.map_det,Matrix.charpoly] using e

/-- Substitution X -> qX is injective when multiplication by q
is injective. This includes a nonzero q over an integral domain,
but does not presume that the cubic quotient is a domain. -/
theorem scaled_X_injective (q : R)
    (hq : Function.Injective (fun x : R => q*x)) :
    Function.Injective
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C q*Polynomial.X)) := by
  have hpow (n : Nat) : Function.Injective (fun x : R => q^n*x) := by
    induction n with
    | zero => simpa using (Function.injective_id : Function.Injective (id : R → R))
    | succ n ih =>
      intro x y h
      apply ih
      apply hq
      simpa [pow_succ',mul_assoc] using h
  intro p r he
  change p.comp (Polynomial.C q*Polynomial.X)=r.comp (Polynomial.C q*Polynomial.X) at he
  ext n
  apply hpow n
  change q^n*p.coeff n=q^n*r.coeff n
  have hc := congrArg (fun f : Polynomial R => f.coeff n) he
  simp only [Polynomial.comp_C_mul_X_coeff] at hc
  simpa only [mul_comm] using hc

/-- The top coefficient of the entire determinant pencil recovers the
reference determinant, even when the reference is singular. -/
theorem pencil_det_coeff_four (H B : M4 R) :
    ((pencil H B).det).coeff 4=H.det := by
  have hneg : (-B).map (Polynomial.C : R →+* Polynomial R)= -B.map (Polynomial.C : R →+* Polynomial R) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.neg_apply,map_neg]
  simpa only [pencil,hneg,sub_eq_add_neg,Fintype.card_fin] using
    Polynomial.coeff_det_X_add_C_card H (-B)

/-- Full pencil balance already contains equality of reference
determinants; it is not a separate spectral hypothesis. -/
theorem reference_det_eq_of_pencil (H0 H1 B0 B1 : M4 R)
    (hp : (pencil H0 B0).det=(pencil H1 B1).det) : H0.det=H1.det := by
  have h := congrArg (fun p : Polynomial R => p.coeff 4) hp
  simpa only [pencil_det_coeff_four] using h

/-- Common pencil determinant and common determinant of the
reference inverse imply common characteristic polynomial. The
hypotheses refer to a whole polynomial, not a sampled matrix. -/
theorem common_charpoly (H0 H1 B0 B1 J0 J1 : M4 R) (q : R)
    (h0 : H0*J0=q • (1 : M4 R))
    (h1 : H1*J1=q • (1 : M4 R))
    (hp : (pencil H0 B0).det=(pencil H1 B1).det)
    (hj : J0.det=J1.det)
    (hq : Function.Injective (fun x : R => q*x)) :
    (B0*J0).charpoly=(B1*J1).charpoly := by
  apply scaled_X_injective q hq
  rw [← determinant_transport H0 B0 J0 q h0,
    ← determinant_transport H1 B1 J1 q h1,hp,hj]

/-- The inverse determinants need not be established separately.
They follow from the common reference determinant and regularity
of that scalar, using HJ=qI in each block. -/
theorem inverse_det_equal (H0 H1 J0 J1 : M4 R) (q : R)
    (h0 : H0*J0=q • (1 : M4 R))
    (h1 : H1*J1=q • (1 : M4 R))
    (hd : H0.det=H1.det)
    (hr : Function.Injective (fun x : R => H0.det*x)) :
    J0.det=J1.det := by
  apply hr
  change H0.det*J0.det=H0.det*J1.det
  have e0 := congrArg Matrix.det h0
  have e1 := congrArg Matrix.det h1
  simp only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one] at e0 e1
  rw [e0,hd,e1]

theorem common_charpoly_of_balanced_pencil (H0 H1 B0 B1 J0 J1 : M4 R) (q : R)
    (h0 : H0*J0=q • (1 : M4 R))
    (h1 : H1*J1=q • (1 : M4 R))
    (hp : (pencil H0 B0).det=(pencil H1 B1).det)
    (hr : Function.Injective (fun x : R => H0.det*x))
    (hq : Function.Injective (fun x : R => q*x)) :
    (B0*J0).charpoly=(B1*J1).charpoly :=
  common_charpoly H0 H1 B0 B1 J0 J1 q h0 h1 hp
    (inverse_det_equal H0 H1 J0 J1 q h0 h1
      (reference_det_eq_of_pencil H0 H1 B0 B1 hp) hr) hq

theorem regular_pow (q : R) (hq : Function.Injective (fun x : R => q*x))
    (n : Nat) : Function.Injective (fun x : R => q^n*x) := by
  induction n with
  | zero => intro x y h; simpa using h
  | succ n ih =>
    intro x y h
    apply ih
    apply hq
    simpa [pow_succ',mul_assoc] using h

/-- A factor of a regular scalar is regular. Here the determinant
identity HJ=qI supplies the factorization q^4=det(H)det(J). -/
theorem reference_det_regular (H J : M4 R) (q : R)
    (h : H*J=q • (1 : M4 R))
    (hq : Function.Injective (fun x : R => q*x)) :
    Function.Injective (fun x : R => H.det*x) := by
  have hd := congrArg Matrix.det h
  simp only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one] at hd
  intro x y he
  change H.det*x=H.det*y at he
  apply regular_pow q hq 4
  change q^4*x=q^4*y
  rw [← hd]
  calc
    _ = J.det*(H.det*x) := by ring
    _ = J.det*(H.det*y) := by rw [he]
    _ = _ := by ring

/-- The entire determinant pencil and regularity of q suffice.
Reference balance and reference regularity are consequences. -/
theorem common_charpoly_of_regular_scalar (H0 H1 B0 B1 J0 J1 : M4 R) (q : R)
    (h0 : H0*J0=q • (1 : M4 R))
    (h1 : H1*J1=q • (1 : M4 R))
    (hp : (pencil H0 B0).det=(pencil H1 B1).det)
    (hq : Function.Injective (fun x : R => q*x)) :
    (B0*J0).charpoly=(B1*J1).charpoly :=
  common_charpoly_of_balanced_pencil H0 H1 B0 B1 J0 J1 q h0 h1 hp
    (reference_det_regular H0 J0 q h0 hq) hq

end Brent.Paper2.Nonlinear.CrossSpectralPencil
