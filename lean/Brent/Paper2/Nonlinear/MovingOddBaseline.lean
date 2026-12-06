import Brent.Paper2.Nonlinear.CrossDerivativeBaseline

/-! The constant odd affine term vanishes with its full moving-root
derivative. The inverse derivative is canceled by the original three
normalized source commutations. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingOddBaseline
open PhysicalSource FirstJetPath CrossBoundary
open PhysicalReference (refR)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem constant_products (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x dx : K) (hx : (refR b x).det≠0) (h k : Fin 4) :
    dj (R b.physical h) 0*movingJ0 b x dx*dj (R b.physical k) 0=
      dj (R b.physical k) 0*movingJ0 b x dx*dj (R b.physical h) 0 := by
  let I := inv (refR b x)
  let B := R b.physical 1
  let M := R b.physical h
  let N := R b.physical k
  have hMN : M*I*N=N*I*M :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO x hx h k
  have hMB : M*I*B=B*I*M :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO x hx h 1
  have hBN : B*I*N=N*I*B :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO x hx 1 k
  have ht : M*I*B*I*N=N*I*B*I*M := by
    calc
      _ = (B*I*M)*I*N := by rw [hMB]
      _ = B*I*(M*I*N) := by noncomm_ring
      _ = B*I*(N*I*M) := by rw [hMN]
      _ = (B*I*N)*I*M := by noncomm_ring
      _ = _ := by rw [hBN]
  change dj M 0*dj I (-(I*(dx • B)*I))*dj N 0=
    dj N 0*dj I (-(I*(dx • B)*I))*dj M 0
  simp only [dj_mul,mul_zero,zero_mul,zero_add,add_zero]
  rw [hMN]
  congr 1
  calc
    _ = -(dx • (M*I*B*I*N)) := by
      simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,
        Matrix.smul_mul,← mul_assoc]
    _ = -(dx • (N*I*B*I*M)) := by rw [ht]
    _ = _ := by
      simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,
        Matrix.smul_mul,← mul_assoc]

theorem constant_odd (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x dx : K) (hx : (refR b x).det≠0) (h k : Fin 4) :
    CommutatorIdentities.odd (dj (R b.physical h) 0)
      (dj (R b.physical k) 0) (movingJ0 b x dx)=0 := by
  exact sub_eq_zero.mpr (constant_products b u hδ hR hO x dx hx h k)

end
end Brent.Paper2.Nonlinear.Receiving.MovingOddBaseline
