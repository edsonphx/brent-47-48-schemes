import Brent.Paper2.Nonlinear.ActualCrossQuotient

/-! The spectral gate is an identity of determinant pencils, not
equality of determinants at one value of the pencil parameter.

C191(12) gives the required homogeneous determinant identity in
the source field. This file proves its passage through the
affine inverse and into the characteristic polynomial over the
cubic coordinate ring, with cancellation charged explicitly. -/
namespace Brent.Paper2.Nonlinear.CrossSpectralPencil
open scoped BigOperators

variable {R : Type*} [CommRing R]
abbrev M4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

def pencil (H B : M4 R) : M4 (Polynomial R) :=
  Polynomial.X • H.map Polynomial.C-B.map Polynomial.C

/-- Exact scalar-rescaled characteristic matrix; no inverse in
the polynomial ring and no assumptions about its zero divisors. -/
theorem pencil_mul (H B J : M4 R) (q : R)
    (h : H*J=q • (1 : M4 R)) :
    pencil H B * J.map Polynomial.C =
      Polynomial.X • (Polynomial.C q • (1 : M4 (Polynomial R)))-
        (B*J).map Polynomial.C := by
  rw [pencil,Matrix.sub_mul,Matrix.smul_mul,← Matrix.map_mul,← Matrix.map_mul,h]
  congr 1
  ext i j
  by_cases hij : i=j <;>
    simp [Matrix.map_apply,Matrix.smul_apply,Matrix.one_apply,hij]

theorem pencil_mul_char (H B J : M4 R) (q : R)
    (h : H*J=q • (1 : M4 R)) :
    pencil H B * J.map Polynomial.C =
      (B*J).charmatrix.map (Polynomial.eval₂RingHom Polynomial.C
        (Polynomial.C q*Polynomial.X)) := by
  rw [pencil_mul H B J q h]
  ext i j
  by_cases hij : i=j <;>
    simp [Matrix.charmatrix_apply,Matrix.map_apply,Matrix.diagonal_apply,
      Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hij,mul_comm]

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
  have hf (p : Polynomial R) :
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C q*Polynomial.X) p =
        p.comp (Polynomial.C q*Polynomial.X) := by rfl
  rw [hf,hf] at he
  have hcomp (p : Polynomial R) :
      p.comp (Polynomial.C q*Polynomial.X) =
        p.sum (fun n a => Polynomial.C (q^n*a)*Polynomial.X^n) := by
    rw [Polynomial.comp,Polynomial.eval₂_eq_sum]
    simp only [mul_pow,← Polynomial.C_pow,← Polynomial.C_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [mul_comm (p.coeff n) (q^n)]
  have hcoeff (p : Polynomial R) (n : Nat) :
      (p.comp (Polynomial.C q*Polynomial.X)).coeff n=q^n*p.coeff n := by
    rw [hcomp,Polynomial.sum,Polynomial.coeff_sum]
    by_cases hn : n∈p.support
    · rw [Finset.sum_eq_single n]
      · simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
      · intro i hi hne
        simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hne,Ne.symm hne]
      · exact fun h => False.elim (h hn)
    · have hz : p.coeff n=0 := Polynomial.notMem_support_iff.mp hn
      rw [hz,mul_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i≠n := fun h => hn (h ▸ hi)
      simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hne,Ne.symm hne]
  ext n
  apply hpow n
  rw [← hcoeff p n,← hcoeff r n,he]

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
  have e0 := congrArg Matrix.det h0
  have e1 := congrArg Matrix.det h1
  simp only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one] at e0 e1
  rw [e0,hd,e1]

theorem common_charpoly_of_balanced_pencil (H0 H1 B0 B1 J0 J1 : M4 R) (q : R)
    (h0 : H0*J0=q • (1 : M4 R))
    (h1 : H1*J1=q • (1 : M4 R))
    (hp : (pencil H0 B0).det=(pencil H1 B1).det)
    (hd : H0.det=H1.det)
    (hr : Function.Injective (fun x : R => H0.det*x))
    (hq : Function.Injective (fun x : R => q*x)) :
    (B0*J0).charpoly=(B1*J1).charpoly :=
  common_charpoly H0 H1 B0 B1 J0 J1 q h0 h1 hp
    (inverse_det_equal H0 H1 J0 J1 q h0 h1 hd hr) hq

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
  apply regular_pow q hq 4
  rw [← hd]
  calc
    _ = J.det*(H.det*x) := by ring
    _ = J.det*(H.det*y) := by rw [he]
    _ = _ := by ring

/-- The entire pencil determinant identity and regularity of q
are enough once the two reference determinants are equal. -/
theorem common_charpoly_of_regular_scalar (H0 H1 B0 B1 J0 J1 : M4 R) (q : R)
    (h0 : H0*J0=q • (1 : M4 R))
    (h1 : H1*J1=q • (1 : M4 R))
    (hp : (pencil H0 B0).det=(pencil H1 B1).det)
    (hd : H0.det=H1.det)
    (hq : Function.Injective (fun x : R => q*x)) :
    (B0*J0).charpoly=(B1*J1).charpoly :=
  common_charpoly_of_balanced_pencil H0 H1 B0 B1 J0 J1 q h0 h1 hp hd
    (reference_det_regular H0 J0 q h0 hq) hq

open CrossPolynomialOperator CrossProjectorBinding

/-- C191(12) to the sixteen divided-difference equations in one
chart. The scalar cancellation is performed inside the coefficient
ring and the cross numerator itself need not vanish. -/
theorem projector_of_pencil (H B J N : M R 8) (q : R) (g : Fin 2)
    (hH : Even8 H) (hB : Even8 B) (hJ : Even8 J)
    (hHJ : H*J=q • (1 : M R 8))
    (hp : (pencil (block H 0) (block B 0)).det=
      (pencil (block H 1) (block B 1)).det)
    (hd : (block H 0).det=(block H 1).det)
    (hq : Function.Injective (fun x : R => q*x)) :
    (projector B J g).mulVec
      (vec (offBlock (CommutatorIdentities.cross B J N) g))=0 := by
  have hh (t : Fin 2) : block H t*block J t=q • (1 : M4 R) := by
    have e := congrArg (fun Z : M R 8 => blockAt8 Z t t) hHJ
    rw [blockAt8_left H J hH t t,blockAt8_smul] at e
    have h1 : blockAt8 (1 : M R 8) t t=1 := by
      ext i j
      fin_cases t <;> fin_cases i <;> fin_cases j <;>
        norm_num [blockAt8,Matrix.one_apply,Fin.ofNat]
    rw [h1] at e
    exact e
  have hc := common_charpoly_of_regular_scalar
    (block H 0) (block H 1) (block B 0) (block B 1)
    (block J 0) (block J 1) q (hh 0) (hh 1) hp hd hq
  have hc' : (block (B*J) 0).charpoly=(block (B*J) 1).charpoly := by
    have e (t : Fin 2) : block (B*J) t=block B t*block J t :=
      blockAt8_left B J hB t t
    rw [e 0,e 1]
    exact hc
  apply projector_cross B J N g hB hJ
  fin_cases g
  · exact hc'
  · exact hc'.symm

end Brent.Paper2.Nonlinear.CrossSpectralPencil
