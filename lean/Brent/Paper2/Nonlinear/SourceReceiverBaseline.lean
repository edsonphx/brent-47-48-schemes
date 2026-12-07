import Brent.Paper2.Nonlinear.PhysicalReference
import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.Nonlinear.DonorCompatibility
import Brent.Paper2.Nonlinear.NormalizedPairing
import Brent.Paper2.Nonlinear.CofactorCommutation

/-! The constant coefficients of the actual receiving commutator
numerators are zero by the full-field alternating pairing and the
actual donor algebra. No specialization argument is required. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceReceiverBaseline
open PhysicalSource
open DonorCompatibility (commute_smul commute_inverse)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def normalized (b : Base K) (h : Fin 4) : M8 (K := K) :=
  R b h*inv (R b 1)

theorem normalized_commutes (b : Base K) (u : UnitOpen b)
    (hδ : DonorAlgebra.delta b≠0) (hR : (R b 1).det≠0)
    (hO : (Om b).det≠0) (i j : Fin 4) :
    Commute (normalized b i) (normalized b j) := by
  have hn (k : Fin 4) :
      normalized b k=inv (Om b)*(D b k*inv (D b 1)).transpose*Om b :=
    NormalizedPairing.all_normalized b u _ _ _
      (DonorAlgebra.reference_right b u hδ) (inv_right _ hR)
      (inv_left _ hO) k
  rw [hn i,hn j]
  exact NormalizedPairing.conjugate_commute _ _ _ _ (inv_right _ hO)
    (DonorAlgebra.physical_commutes b u hδ i j)

theorem refNormalized (b : GraphBase K) (x : K) :
    PhysicalReference.refR b x*inv (R b.physical 1)=
      normalized b.physical 0+x • normalized b.physical 1 := by
  simp only [PhysicalReference.refR,cache_eq,Matrix.add_mul,Matrix.smul_mul,normalized]

theorem refNormalized_commutes (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x : K) (i : Fin 4) :
    Commute (normalized b.physical i) (PhysicalReference.refR b x*inv (R b.physical 1)) := by
  rw [refNormalized]
  exact (normalized_commutes b.physical u hδ hR hO i 0).add_right
    (commute_smul _ _ x (normalized_commutes b.physical u hδ hR hO i 1))

/-- Exact constant receiving cofactor identity at every value of the
reference pencil. Unlike inverse normalization, this remains valid
when that pencil is singular. No determinant of the varying reference
is a premise, and no specialization is used to prove vanishing. -/
theorem constant_cofactor (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (i j : Fin 4) :
    R b.physical i * (PhysicalReference.refR b x).adjugate * R b.physical j -
      R b.physical j * (PhysicalReference.refR b x).adjugate * R b.physical i = 0 := by
  have hab := refNormalized_commutes b u hδ hR hO x i
  have hac := normalized_commutes b.physical u hδ hR hO i j
  have hbc := (refNormalized_commutes b u hδ hR hO x j).symm
  rw [CofactorCommutation.rebase_triple _ _ _ (R b.physical 1)
    (inv (R b.physical 1)) (inv_left _ hR) hab hac hbc, sub_self]

/-- The constant cross cofactor vanishes on the full reference pencil,
including its singular members. This is the original physical source
identity before any selected formal root or anchor is substituted. -/
theorem constant_cross_cofactor (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (l m : K) (i : Fin 4) :
    PhysicalReference.refR b m * (PhysicalReference.refR b l).adjugate * R b.physical i -
      R b.physical i * (PhysicalReference.refR b l).adjugate *
        PhysicalReference.refR b m = 0 := by
  have h0 := sub_eq_zero.mp (constant_cofactor b u hδ hR hO l 0 i)
  have h1 := sub_eq_zero.mp (constant_cofactor b u hδ hR hO l 1 i)
  simp only [PhysicalReference.refR, cache_eq, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul] at h0 h1 ⊢
  rw [h0, h1, sub_self]

theorem ref_inv_binding (b : GraphBase K) (x : K)
    (hR : (R b.physical 1).det≠0)
    (hx : (PhysicalReference.refR b x).det≠0) :
    inv (PhysicalReference.refR b x*inv (R b.physical 1))=
      R b.physical 1*inv (PhysicalReference.refR b x) := by
  apply inv_of_right
  calc
    _ = PhysicalReference.refR b x*(inv (R b.physical 1)*R b.physical 1)*
      inv (PhysicalReference.refR b x) := by noncomm_ring
    _ = _ := by rw [inv_left _ hR,mul_one,inv_right _ hx]

theorem ref_norm_eq (b : GraphBase K) (x : K)
    (hR : (R b.physical 1).det≠0)
    (hx : (PhysicalReference.refR b x).det≠0) (A : M8 (K:=K)) :
    A*inv (PhysicalReference.refR b x)=
      (A*inv (R b.physical 1))*inv (PhysicalReference.refR b x*inv (R b.physical 1)) := by
  rw [ref_inv_binding b x hR hx]
  calc
    _ = A*(inv (R b.physical 1)*R b.physical 1)*inv (PhysicalReference.refR b x) := by
      rw [inv_left _ hR,mul_one]
    _ = _ := by noncomm_ring

theorem constant_odd (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x : K) (hx : (PhysicalReference.refR b x).det≠0)
    (i j : Fin 4) :
    R b.physical i*inv (PhysicalReference.refR b x)*R b.physical j=
      R b.physical j*inv (PhysicalReference.refR b x)*R b.physical i := by
  have h := sub_eq_zero.mp (constant_cofactor b u hδ hR hO x i j)
  have ha : (PhysicalReference.refR b x).adjugate =
      (PhysicalReference.refR b x).det • inv (PhysicalReference.refR b x) := by
    calc
      _ = ((PhysicalReference.refR b x).adjugate * PhysicalReference.refR b x) *
          inv (PhysicalReference.refR b x) := by
        rw [mul_assoc, inv_right _ hx, mul_one]
      _ = _ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  rw [ha] at h
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h
  ext a c
  apply mul_left_cancel₀ hx
  exact congrFun (congrFun h a) c

theorem constant_cross (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (l m : K) (hl : (PhysicalReference.refR b l).det≠0) (i : Fin 4) :
    PhysicalReference.refR b m*inv (PhysicalReference.refR b l)*R b.physical i=
      R b.physical i*inv (PhysicalReference.refR b l)*PhysicalReference.refR b m := by
  simp only [PhysicalReference.refR,cache_eq,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul]
  rw [constant_odd b u hδ hR hO l hl 0 i,
    constant_odd b u hδ hR hO l hl 1 i]

end Brent.Paper2.Nonlinear.Receiving.SourceReceiverBaseline
