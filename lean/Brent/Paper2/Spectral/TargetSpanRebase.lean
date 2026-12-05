import Brent.Paper2.Spectral.FormalTargetPlane

/-! Rebase a three-dimensional word span using any actual unit
three-row minor. This is independent of the canonical basis and
therefore suitable for the nine physical reference frames. -/
namespace Brent.Paper2.Spectral.TargetSpanRebase
open scoped BigOperators
variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

theorem factor_through_selected (U : Matrix ι (Fin 3) R)
    (V : Matrix (Fin 3) κ R) (sel : Fin 3 → κ)
    (rows : Fin 3 → ι)
    (hu : IsUnit (((U*V).submatrix rows sel).det)) :
    ∃ T : Matrix (Fin 3) κ R, (U*V).submatrix id sel*T=U*V := by
  let A := U.submatrix rows id
  let B := V.submatrix id sel
  have hab : (U*V).submatrix rows sel=A*B := by
    ext i j
    rfl
  rw [hab,Matrix.det_mul] at hu
  have hb : IsUnit B.det := isUnit_of_mul_isUnit_right hu
  refine ⟨B⁻¹*V,?_⟩
  have hcol : (U*V).submatrix id sel=U*B := by
    ext i j
    rfl
  rw [hcol]
  calc
    _ = U*(B*B⁻¹)*V := by noncomm_ring
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hb,mul_one]

/-! Six even homogeneous products: I,a,a²,c²,bc,b².
The canonical pencil identities give a three-column factorization
of these six products. This notion survives a parity-preserving
change of the four homogeneous coordinates. -/
namespace Homogeneous
variable {A : Type*} [Ring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

def evenWord (a b c : A) : Fin 6 → A :=
  ![1,a,a*a,c*c,b*c,b*b]

def basisWord (a c : A) : Fin 3 → A := ![1,a,c*c]

def E (a b c : A) (u : Fin 4 → R) : A :=
  u 0 • 1+u 1 • a
def O (a b c : A) (u : Fin 4 → R) : A :=
  u 2 • b+u 3 • c

def evenProduct (u v : Fin 4 → R) : Fin 6 → R :=
  ![u 0*v 0,u 0*v 1+u 1*v 0,u 1*v 1,0,0,0]
def oddProduct (u v : Fin 4 → R) : Fin 6 → R :=
  ![0,0,0,u 3*v 3,u 2*v 3+u 3*v 2,u 2*v 2]

theorem even_product (a b c : A) (u v : Fin 4 → R) :
    E a b c u*E a b c v=
      ∑ i : Fin 6, evenProduct u v i • evenWord a b c i := by
  simp [E,evenProduct,evenWord,Fin.sum_univ_succ,mul_add,add_mul,
    smul_mul_assoc,mul_smul_comm,smul_smul,add_smul]
  abel

theorem odd_product (a b c : A) (u v : Fin 4 → R) (hbc : Commute b c) :
    O a b c u*O a b c v=
      ∑ i : Fin 6, oddProduct u v i • evenWord a b c i := by
  simp [O,oddProduct,evenWord,Fin.sum_univ_succ,mul_add,add_mul,
    smul_mul_assoc,mul_smul_comm,smul_smul,add_smul,← hbc.eq]
  abel

end Homogeneous

section Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev M := Matrix I I R

def wordColumns (w : Fin 6 → M (R:=R) (I:=I)) :
    Matrix (I × I) (Fin 6) R := fun i j => w j i.1 i.2
def basisColumns (w : Fin 3 → M (R:=R) (I:=I)) :
    Matrix (I × I) (Fin 3) R := fun i j => w j i.1 i.2

/-- Multiplying every homogeneous quadratic by the square of the
new inverse reference preserves its three-column factorization. -/
theorem right_factor
    (w : Fin 6 → M (R:=R) (I:=I)) (b : Fin 3 → M (R:=R) (I:=I))
    (C : Matrix (Fin 3) (Fin 6) R)
    (h : ∀ j, w j=∑ i, C i j • b i)
    (Z : M (R:=R) (I:=I)) :
    wordColumns (fun j => w j*Z)=basisColumns (fun i => b i*Z)*C := by
  ext i j
  change (w j*Z) i.1 i.2=_
  rw [h j,Matrix.sum_mul]
  simp [wordColumns,basisColumns,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem linear_mix
    (w : Fin 6 → M (R:=R) (I:=I)) (b : Fin 3 → M (R:=R) (I:=I))
    (C : Matrix (Fin 3) (Fin 6) R)
    (h : ∀ j, w j=∑ i, C i j • b i)
    (D : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) :
    (∑ l, D l j • w l)=∑ i, (C*D) i j • b i := by
  simp_rw [h,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm]

/-- The six normalized quadratic words in a new homogeneous frame
are obtained from the original six by a coefficient matrix and
common right multiplication. -/
theorem normalize_products (f g z : M (R:=R) (I:=I))
    (hz : Commute z g) :
    (f*z)*(g*z)=(f*g)*(z*z) := by
  calc
    _ = f*(z*g)*z := by noncomm_ring
    _ = _ := by rw [hz.eq]; noncomm_ring

end Matrix
end Brent.Paper2.Spectral.TargetSpanRebase
