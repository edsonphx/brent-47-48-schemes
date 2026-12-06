import Brent.Paper2.Nonlinear.CrossRulingReferenceCompanion
import Brent.Paper2.Nonlinear.QuadraticCompanionPencil
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic

/-! Exact affine determinants for the original graph-rank reference tables.

The checked companion bases transport to every coefficient ring. Constant
matrix identities assemble the original affine inverses, and cancellation
is performed only in the free polynomial ring. No identity in
characteristic zero is inferred from this residue-field certificate.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingReferencePencils

open CrossRuling CrossRulingReferenceCompanion

/-- The six coefficient identities of the original two-sided affine inverse. -/
structure InverseCoefficients (r : Ref) (g : Fin 2) : Prop where
  right_constant : block r.r g*block r.j0 g=1
  left_constant : block r.j0 g*block r.r g=1
  right_linear : block r.r g*block r.j1 g+block r.u g*block r.j0 g=
    r.s • (1 : M 4)
  left_linear : block r.j0 g*block r.u g+block r.j1 g*block r.r g=
    r.s • (1 : M 4)
  right_quadratic : block r.u g*block r.j1 g=r.b • (1 : M 4)
  left_quadratic : block r.j1 g*block r.u g=r.b • (1 : M 4)

theorem reference837_inverse_coefficients (g : Fin 2) :
    InverseCoefficients reference837 g := by
  fin_cases g <;> constructor <;> apply Matrix.ext <;> decide +kernel

theorem reference849_inverse_coefficients (g : Fin 2) :
    InverseCoefficients reference849 g := by
  fin_cases g <;> constructor <;> apply Matrix.ext <;> decide +kernel

/-- The source operator in the checked companion basis recovers the
unchanged tangent block after multiplication by the receiving block. -/
theorem operator837_receiving (g : Fin 2) :
    referenceOperator reference837 g*block reference837.r g=block reference837.u g := by
  fin_cases g <;> apply Matrix.ext <;> decide +kernel

theorem operator849_receiving (g : Fin 2) :
    referenceOperator reference849 g*block reference849.r g=block reference849.u g := by
  fin_cases g <;> apply Matrix.ext <;> decide +kernel

/-- Both original parity blocks have the same constant determinant. -/
theorem receiving837_det (g : Fin 2) : (block reference837.r g).det=(182 : F) := by
  rw [← SmallDet.det4_eq]
  fin_cases g <;> decide +kernel

theorem receiving849_det (g : Fin 2) : (block reference849.r g).det=(19 : F) := by
  rw [← SmallDet.det4_eq]
  fin_cases g <;> decide +kernel

section Mapped
variable {R : Type*} [CommRing R]

def mappedPencil (f : F →+* R) (r : Ref) (g : Fin 2) (c : R) :
    Matrix (Fin 4) (Fin 4) R :=
  f.mapMatrix (block r.r g)+c • f.mapMatrix (block r.u g)

def mappedInverse (f : F →+* R) (r : Ref) (g : Fin 2) (c : R) :
    Matrix (Fin 4) (Fin 4) R :=
  f.mapMatrix (block r.j0 g)+c • f.mapMatrix (block r.j1 g)

def scalarPencil (f : F →+* R) (r : Ref) (c : R) : R :=
  1+c*f r.s+c^2*f r.b

private theorem map_matrix_smul (f : F →+* R) (a : F) (A : M 4) :
    f.mapMatrix (a • A)=f a • f.mapMatrix A := by
  ext i j
  exact f.map_mul a (A i j)

private theorem map_companion (f : F →+* R) (s b : F) :
    f.mapMatrix (companion s b)=
      QuadraticCompanionPencil.doubledCompanion (f s) (f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply,Matrix.map_apply,companion,
      QuadraticCompanionPencil.doubledCompanion]

theorem mapped_inverse_of_coefficients (f : F →+* R) (r : Ref) (g : Fin 2)
    (c : R) (h : InverseCoefficients r g) :
    mappedPencil f r g c*mappedInverse f r g c=
        scalarPencil f r c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
      mappedInverse f r g c*mappedPencil f r g c=
        scalarPencil f r c • (1 : Matrix (Fin 4) (Fin 4) R) := by
  dsimp only [mappedPencil,mappedInverse,scalarPencil]
  constructor
  · apply QuadraticCompanionPencil.affine_mul_of_coefficients
    · simpa only [map_mul,map_one] using congrArg f.mapMatrix h.right_constant
    · simpa only [map_add,map_mul,map_matrix_smul,map_one] using
        congrArg f.mapMatrix h.right_linear
    · simpa only [map_mul,map_matrix_smul,map_one] using
        congrArg f.mapMatrix h.right_quadratic
  · apply QuadraticCompanionPencil.affine_mul_of_coefficients
    · simpa only [map_mul,map_one] using congrArg f.mapMatrix h.left_constant
    · simpa only [map_add,map_mul,map_matrix_smul,map_one] using
        congrArg f.mapMatrix h.left_linear
    · simpa only [map_mul,map_matrix_smul,map_one] using
        congrArg f.mapMatrix h.left_quadratic

theorem mapped837_inverse (f : F →+* R) (g : Fin 2) (c : R) :
    mappedPencil f reference837 g c*mappedInverse f reference837 g c=
        scalarPencil f reference837 c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
      mappedInverse f reference837 g c*mappedPencil f reference837 g c=
        scalarPencil f reference837 c • (1 : Matrix (Fin 4) (Fin 4) R) :=
  mapped_inverse_of_coefficients f reference837 g c (reference837_inverse_coefficients g)

theorem mapped849_inverse (f : F →+* R) (g : Fin 2) (c : R) :
    mappedPencil f reference849 g c*mappedInverse f reference849 g c=
        scalarPencil f reference849 c • (1 : Matrix (Fin 4) (Fin 4) R) ∧
      mappedInverse f reference849 g c*mappedPencil f reference849 g c=
        scalarPencil f reference849 c • (1 : Matrix (Fin 4) (Fin 4) R) :=
  mapped_inverse_of_coefficients f reference849 g c (reference849_inverse_coefficients g)

private theorem mapped_pencil_det_of_companion (f : F →+* R) (r : Ref)
    (g : Fin 2) (S T : M 4) (d : F) (c : R)
    (hST : S*T=1)
    (hAS : referenceOperator r g*S=S*companion r.s r.b)
    (hAR : referenceOperator r g*block r.r g=block r.u g)
    (hR : (block r.r g).det=d) :
    (mappedPencil f r g c).det=f d*(scalarPencil f r c)^2 := by
  have hST' := congrArg (fun A : M 4 => (f.mapMatrix A).det) hST
  simp only [map_mul,map_one,Matrix.det_mul,Matrix.det_one] at hST'
  have hS : IsUnit (f.mapMatrix S).det :=
    IsUnit.of_mul_eq_one (f.mapMatrix T).det hST'
  have hAS' : f.mapMatrix (referenceOperator r g)*f.mapMatrix S=
      f.mapMatrix S*QuadraticCompanionPencil.doubledCompanion (f r.s) (f r.b) := by
    simpa only [map_mul,map_companion] using congrArg f.mapMatrix hAS
  have hD := QuadraticCompanionPencil.affine_det_of_similarity
    (f.mapMatrix (referenceOperator r g)) (f.mapMatrix S) (f r.s) (f r.b) c hS hAS'
  have hAR' : f.mapMatrix (referenceOperator r g)*f.mapMatrix (block r.r g)=
      f.mapMatrix (block r.u g) := by
    simpa only [map_mul] using congrArg f.mapMatrix hAR
  have hf : mappedPencil f r g c=
      (1+c • f.mapMatrix (referenceOperator r g))*f.mapMatrix (block r.r g) := by
    rw [add_mul,one_mul,Matrix.smul_mul,hAR'] <;> rfl
  rw [hf,Matrix.det_mul,hD,← f.map_det,hR]
  exact mul_comm _ _

/-- The receiving determinant is transported from the checked original
companion basis, using only two two-dimensional determinant factors. -/
theorem mapped837_determinant (f : F →+* R) (g : Fin 2) (c : R) :
    (mappedPencil f reference837 g c).det=(182 : R)*(scalarPencil f reference837 c)^2 := by
  simpa only [map_ofNat] using mapped_pencil_det_of_companion f reference837 g
    (referenceBasis reference837 g) (basisInverse837 g) 182 c
    (basis837_inverse g).2 (operator837_companion g)
    (operator837_receiving g) (receiving837_det g)

theorem mapped849_determinant (f : F →+* R) (g : Fin 2) (c : R) :
    (mappedPencil f reference849 g c).det=(19 : R)*(scalarPencil f reference849 c)^2 := by
  simpa only [map_ofNat] using mapped_pencil_det_of_companion f reference849 g
    (referenceBasis reference849 g) (basisInverse849 g) 19 c
    (basis849_inverse g).2 (operator849_companion g)
    (operator849_receiving g) (receiving849_det g)

section Domain
variable [IsDomain R]

theorem mapped837_inverse_determinant (f : F →+* R) (g : Fin 2) (c : R)
    (hq : scalarPencil f reference837 c≠0) :
    (mappedInverse f reference837 g c).det=(791 : R)*(scalarPencil f reference837 c)^2 := by
  apply QuadraticCompanionPencil.inverse_det_of_scalar_product
    (mappedPencil f reference837 g c) _ _ 182 791 hq
    (mapped837_inverse f g c).1 (mapped837_determinant f g c)
  simpa only [map_mul,map_one,map_ofNat] using
    congrArg f (show (182 : F)*791=1 by decide +kernel)

theorem mapped849_inverse_determinant (f : F →+* R) (g : Fin 2) (c : R)
    (hq : scalarPencil f reference849 c≠0) :
    (mappedInverse f reference849 g c).det=(215 : R)*(scalarPencil f reference849 c)^2 := by
  apply QuadraticCompanionPencil.inverse_det_of_scalar_product
    (mappedPencil f reference849 g c) _ _ 19 215 hq
    (mapped849_inverse f g c).1 (mapped849_determinant f g c)
  simpa only [map_mul,map_one,map_ofNat] using
    congrArg f (show (19 : F)*215=1 by decide +kernel)

end Domain
end Mapped

noncomputable section Free
local instance : Fact (Nat.Prime 1021) := ⟨by decide +kernel⟩

abbrev Free := MvPolynomial (Fin 2) F

def freeQ : Free := scalarPencil MvPolynomial.C reference837 (MvPolynomial.X 0)
def freeR : Free := scalarPencil MvPolynomial.C reference849 (MvPolynomial.X 1)
def freeReceiving837 (g : Fin 2) : Matrix (Fin 4) (Fin 4) Free :=
  mappedPencil MvPolynomial.C reference837 g (MvPolynomial.X 0)
def freeReceiving849 (g : Fin 2) : Matrix (Fin 4) (Fin 4) Free :=
  mappedPencil MvPolynomial.C reference849 g (MvPolynomial.X 1)
def freeInverse837 (g : Fin 2) : Matrix (Fin 4) (Fin 4) Free :=
  mappedInverse MvPolynomial.C reference837 g (MvPolynomial.X 0)
def freeInverse849 (g : Fin 2) : Matrix (Fin 4) (Fin 4) Free :=
  mappedInverse MvPolynomial.C reference849 g (MvPolynomial.X 1)

/-- The original denominator has constant coefficient one in the free ring. -/
theorem freeQ_ne_zero : freeQ≠0 := by
  intro h
  have hc := congrArg (MvPolynomial.constantCoeff : Free →+* F) h
  simpa [freeQ,scalarPencil] using hc

theorem freeR_ne_zero : freeR≠0 := by
  intro h
  have hc := congrArg (MvPolynomial.constantCoeff : Free →+* F) h
  simpa [freeR,scalarPencil] using hc

theorem free837_inverse (g : Fin 2) :
    freeReceiving837 g*freeInverse837 g=freeQ • (1 : Matrix (Fin 4) (Fin 4) Free) ∧
      freeInverse837 g*freeReceiving837 g=freeQ • (1 : Matrix (Fin 4) (Fin 4) Free) :=
  mapped837_inverse MvPolynomial.C g (MvPolynomial.X 0)

theorem free849_inverse (g : Fin 2) :
    freeReceiving849 g*freeInverse849 g=freeR • (1 : Matrix (Fin 4) (Fin 4) Free) ∧
      freeInverse849 g*freeReceiving849 g=freeR • (1 : Matrix (Fin 4) (Fin 4) Free) :=
  mapped849_inverse MvPolynomial.C g (MvPolynomial.X 1)

theorem free837_determinant (g : Fin 2) : (freeReceiving837 g).det=182*freeQ^2 :=
  mapped837_determinant MvPolynomial.C g (MvPolynomial.X 0)

theorem free849_determinant (g : Fin 2) : (freeReceiving849 g).det=19*freeR^2 :=
  mapped849_determinant MvPolynomial.C g (MvPolynomial.X 1)

/-- This identity is proved before evaluating either free coordinate. -/
theorem free837_inverse_determinant (g : Fin 2) : (freeInverse837 g).det=791*freeQ^2 :=
  mapped837_inverse_determinant MvPolynomial.C g (MvPolynomial.X 0) freeQ_ne_zero

theorem free849_inverse_determinant (g : Fin 2) : (freeInverse849 g).det=215*freeR^2 :=
  mapped849_inverse_determinant MvPolynomial.C g (MvPolynomial.X 1) freeR_ne_zero

end Free
end Brent.Paper2.Nonlinear.CrossRulingReferencePencils
