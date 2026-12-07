import Brent.Paper2.Nonlinear.DonorEvenPencilDeterminant
import Brent.Paper2.Nonlinear.ReceiverEvenPencilDeterminant
import Brent.Paper2.Nonlinear.ReceiverPolynomialBinding
import Mathlib.Tactic.LinearCombination

/-! Exact homogeneous even pencil determinants for the actual source.
The equalities are polynomial coefficient identities over characteristic zero. -/
namespace Brent.Paper2.Nonlinear.SourceEvenDet
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem donor_poly (b : Base K) (x y : K) :
    (x • DonorPolynomial.P b 0+y • DonorPolynomial.P b 1).det =
    (x • DonorPolynomial.P (flip b) 0+y • DonorPolynomial.P (flip b) 1).det :=
  DonorEvenPencilDeterminant.pencil_det_flip b x y

theorem donor_factor (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    donor b h=(DonorPolynomial.denominator b)⁻¹ •
      (Matrix.diagonal (DonorPolynomial.rowScale b)*DonorPolynomial.P b h*
        Matrix.diagonal (DonorPolynomial.colScale b)) := by
  ext i j
  have hh := DonorPolynomial.reduced_binding b u h i j
  simp [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul]
  field_simp [DonorPolynomial.denominator_ne b u] <;> linear_combination -hh

theorem donor_pencil (b : Base K) (u : UnitOpen b) (x y : K) :
    (x • donor b 0+y • donor b 1).det=
      (x • donor (flip b) 0+y • donor (flip b) 1).det := by
  have hf (p : Base K) (v : UnitOpen p) :
      x • donor p 0+y • donor p 1=(DonorPolynomial.denominator p)⁻¹ •
      (Matrix.diagonal (DonorPolynomial.rowScale p)*
        (x • DonorPolynomial.P p 0+y • DonorPolynomial.P p 1)*
        Matrix.diagonal (DonorPolynomial.colScale p)) := by
    rw [donor_factor p v 0,donor_factor p v 1]
    ext i j
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_mul,
      Matrix.mul_diagonal,smul_eq_mul] <;> ring
  rw [hf b u,hf (flip b) u.flip]
  simp only [Matrix.det_smul,Matrix.det_mul,Fintype.card_fin,
    DonorPolynomial.rowScale_flip,DonorPolynomial.colScale_flip,
    DonorPolynomial.denominator_flip,inv_neg,donor_poly b x y]
  ring

theorem recvDen_ne (b : Base K) (u : UnitOpen b) : recvDen b≠0 := by
  simp [recvDen,DonorPolynomial.denominator_ne b u,u.z,u.A,u.T,u.A1,k,u.k]

theorem recvDen_flip (b : Base K) : recvDen (flip b)= -recvDen b := by
  unfold recvDen
  rw [DonorPolynomial.denominator_flip]
  simp only [PhysicalSource.flip, k]
  ring

theorem recvRow_flip (b : Base K) : recvRow (flip b)=recvRow b := rfl

theorem receiver_poly (b : Base K) (x y : K) :
    (x • recvP b 0+y • recvP b 1).det=
      (x • recvP (flip b) 0+y • recvP (flip b) 1).det :=
  ReceiverEvenPencilDeterminant.pencil_det_flip b x y

theorem recv_factor (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    recvRaw b h=(recvDen b)⁻¹ •
      (Matrix.diagonal (recvRow b)*recvP b h*
        Matrix.diagonal (DonorPolynomial.colScale b)) := by
  ext i j
  have hh := recv_binding b u h i j
  simp [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul]
  field_simp [recvDen_ne b u] <;> linear_combination -hh

theorem receiver_raw_pencil (b : Base K) (u : UnitOpen b) (x y : K) :
    (x • recvRaw b 0+y • recvRaw b 1).det=
      (x • recvRaw (flip b) 0+y • recvRaw (flip b) 1).det := by
  have hf (p : Base K) (v : UnitOpen p) :
      x • recvRaw p 0+y • recvRaw p 1=(recvDen p)⁻¹ •
      (Matrix.diagonal (recvRow p)*(x • recvP p 0+y • recvP p 1)*
        Matrix.diagonal (DonorPolynomial.colScale p)) := by
    rw [recv_factor p v 0,recv_factor p v 1]
    ext i j
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_mul,
      Matrix.mul_diagonal,smul_eq_mul] <;> ring
  rw [hf b u,hf (flip b) u.flip]
  simp only [Matrix.det_smul,Matrix.det_mul,Fintype.card_fin,recvRow_flip,
    DonorPolynomial.colScale_flip,recvDen_flip,inv_neg,receiver_poly b x y]
  ring

end Brent.Paper2.Nonlinear.SourceEvenDet
