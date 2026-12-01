import Brent.Paper2.Nonlinear.ActualCubic
import Brent.Paper2.Nonlinear.NormalizedPairing

/-! The constant coefficients of the actual receiving commutator
numerators are zero by the full-field alternating pairing and the
actual donor algebra. No specialization argument is required. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceReceiverBaseline
open PhysicalSource
open DonorCompatibility (commute_smul commute_inverse)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def normalized (b : Base K) (h : Fin 4) : M8 :=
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
  let B := PhysicalReference.refR b x*inv (R b.physical 1)
  let N := normalized b.physical
  have hB : B.det≠0 := by
    have h := congrArg Matrix.det (inv_right (PhysicalReference.refR b x) hx)
    have hu := congrArg Matrix.det (inv_left (R b.physical 1) hR)
    rw [Matrix.det_mul,Matrix.det_one] at h hu
    unfold B
    rw [Matrix.det_mul]
    exact mul_ne_zero hx (fun hz => by rw [hz,zero_mul] at hu; exact zero_ne_one hu)
  have hN : ∀ k : Fin 4, Commute (N k) (inv B) := by
    intro k
    exact commute_inverse _ _ hB (refNormalized_commutes b u hδ hR hO x k)
  have he (k : Fin 4) : R b.physical k=N k*R b.physical 1 := by
    unfold N normalized
    rw [mul_assoc,inv_left _ hR,mul_one]
  calc
    _ = N i*inv B*N j*R b.physical 1 := by
      rw [ref_norm_eq b x hR hx,he j]
      change N i*inv B*(N j*R b.physical 1)=_
      noncomm_ring
    _ = N j*inv B*N i*R b.physical 1 := by
      have h := normalized_commutes b.physical u hδ hR hO i j
      calc
        _ = inv B*(N i*N j)*R b.physical 1 := by rw [(hN i).eq]; noncomm_ring
        _ = inv B*(N j*N i)*R b.physical 1 := by rw [h.eq]
        _ = _ := by rw [← (hN j).eq]; noncomm_ring
    _ = _ := by
      rw [ref_norm_eq b x hR hx,he i]
      change _=N j*inv B*(N i*R b.physical 1)
      noncomm_ring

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
