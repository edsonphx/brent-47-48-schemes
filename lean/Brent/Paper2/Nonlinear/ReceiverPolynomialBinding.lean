import Brent.Paper2.Nonlinear.ReceiverEvenPencilData
import Brent.Paper2.Nonlinear.DonorPolynomialBinding

/-! Bind the original reduced receiving coefficients without expanding the
physical source matrices. The eight diagonal graph identities are checked separately. -/
namespace Brent.Paper2.Nonlinear.SourceEvenDet
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def receiverGraphScale (b : Base K) : K :=
  DonorPolynomial.graphDen b*b.z*b.A*b.T*(b.A+1)*k b

theorem recv_row_weight_factor (b : Base K) (i : Fin 4) :
    recvRow b i*recvWeight b i=receiverGraphScale b*evenRow b i := by
  fin_cases i <;>
    simp [recvRow, recvWeight, receiverGraphScale, DonorPolynomial.graphDen, evenRow] <;> ring

theorem recv_source_part_binding (b : Base K) (u : UnitOpen b)
    (h : Fin 2) (i j : Fin 4) :
    recvRow b i*(recvWeight b i*DonorPolynomial.smallH b (Fin.castLE (by decide) h) i j)*
      DonorPolynomial.colScale b j = recvDen b*H b (Fin.castLE (by decide) h) i j := by
  change recvRow b i*(recvWeight b i*DonorPolynomial.smallH b (Fin.castLE (by decide) h) i j)*
    evenColumn b j = _
  calc
    _ = (recvRow b i*recvWeight b i)*
        (DonorPolynomial.smallH b (Fin.castLE (by decide) h) i j*evenColumn b j) := by ring
    _ = receiverGraphScale b*(evenRow b i*
        DonorPolynomial.smallH b (Fin.castLE (by decide) h) i j*evenColumn b j) := by
      rw [recv_row_weight_factor]
      ring
    _ = receiverGraphScale b*(8*Hpoly b (Fin.castLE (by decide) h) i j) := by
      rw [DonorPolynomial.smallH_factor]
    _ = recvDen b*H b (Fin.castLE (by decide) h) i j := by
      simp only [recvDen, receiverGraphScale, DonorPolynomial.denominator, H]
      field_simp [sourceDen_ne_zero b u]
      <;> ring

theorem recv_graph_part_binding (b : Base K) (u : UnitOpen b) (h : Fin 2) (i : Fin 4) :
    recvRow b i*recvGraph b h i*DonorPolynomial.colScale b i =
      recvDen b*Eprime b (Fin.castLE (by decide) h) i := by
  have hk : k b ≠ 0 := u.k
  fin_cases h <;> fin_cases i <;>
    simp [recvRow, recvGraph, recvDen, DonorPolynomial.colScale,
      DonorPolynomial.denominator, DonorPolynomial.graphDen,
      Eprime, Eraw, pair, reflectScale, sourceDen] <;>
    (try simp only [show b.A+b.T^2=k b from rfl]) <;>
    field_simp [u.A, u.T, u.A1, hk, u.sr, u.sr1, u.G, u.wz, u.z2, u.w, u.z1, u.z] <;> ring

theorem recv_binding (b : Base K) (u : UnitOpen b) (h : Fin 2) (i j : Fin 4) :
    recvRow b i*recvP b h i j*DonorPolynomial.colScale b j =
      recvDen b*recvRaw b h i j := by
  have hH := recv_source_part_binding b u h i j
  by_cases hij : i=j
  · subst j
    have hE := recv_graph_part_binding b u h i
    simp only [recvP, recvRaw, Matrix.sub_apply, diag, ite_true]
    linear_combination hH-hE
  · simp only [recvP, recvRaw, Matrix.sub_apply, diag, hij, if_false, sub_zero]
    exact hH

end Brent.Paper2.Nonlinear.SourceEvenDet
