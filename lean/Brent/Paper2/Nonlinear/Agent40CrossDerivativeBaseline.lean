import Brent.Paper2.Nonlinear.Agent40CrossDerivativeEvenPencils

/-! The constant receiver commutator is zero over the moving
dual-number roots, not only after taking the constant projection.
In particular the derivative of the constant affine term must be
subtracted before any graph coefficient-row calculation. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent40CrossDerivative
open PhysicalSource FirstJetPath Agent26CrossBoundary
open PhysicalReference (refR)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem constant_triple (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (l m : K) (hl : (refR b l).det≠0) (h : Fin 4) :
    refR b m*inv (refR b l)*R b.physical 1*inv (refR b l)*R b.physical h=
      R b.physical h*inv (refR b l)*R b.physical 1*inv (refR b l)*refR b m := by
  let I := inv (refR b l)
  let M := refR b m
  let B := R b.physical 1
  let N := R b.physical h
  have hMB : M*I*B=B*I*M :=
    SourceReceiverBaseline.constant_cross b u hδ hR hO l m hl 1
  have hMN : M*I*N=N*I*M :=
    SourceReceiverBaseline.constant_cross b u hδ hR hO l m hl h
  have hBN : B*I*N=N*I*B :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO l hl 1 h
  change M*I*B*I*N=N*I*B*I*M
  calc
    _ = (B*I*M)*I*N := by rw [hMB]
    _ = B*I*(M*I*N) := by noncomm_ring
    _ = B*I*(N*I*M) := by rw [hMN]
    _ = (B*I*N)*I*M := by noncomm_ring
    _ = _ := by rw [hBN]

/-- Exact derivative of R(m) R(l)^(-1) R(h) and its reverse.
The inverse contributes -R(l)^(-1) R'(l) R(l)^(-1).
The three normalized commuting source factors allow its entire
derivative to cancel, for arbitrary velocities. -/
theorem moving_constant_products (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (l m dl dm : K) (hl : (refR b l).det≠0) (h : Fin 4) :
    movingR b m dm*movingJ0 b l dl*dj (R b.physical h) 0=
      dj (R b.physical h) 0*movingJ0 b l dl*movingR b m dm := by
  let I := inv (refR b l)
  let M := refR b m
  let B := R b.physical 1
  let N := R b.physical h
  have hMN : M*I*N=N*I*M :=
    SourceReceiverBaseline.constant_cross b u hδ hR hO l m hl h
  have hBN : B*I*N=N*I*B :=
    SourceReceiverBaseline.constant_odd b u hδ hR hO l hl 1 h
  have ht : M*I*B*I*N=N*I*B*I*M :=
    constant_triple b u hδ hR hO l m hl h
  change dj M (dm • B)*dj I (-(I*(dl • B)*I))*dj N 0=
    dj N 0*dj I (-(I*(dl • B)*I))*dj M (dm • B)
  simp only [dj_mul,mul_zero,zero_mul,zero_add,add_zero]
  rw [hMN]
  congr 1
  calc
    _ = -(dl • (M*I*B*I*N))+dm • (B*I*N) := by
      simp only [Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,
        Matrix.mul_smul,Matrix.smul_mul,← mul_assoc]
    _ = -(dl • (N*I*B*I*M))+dm • (N*I*B) := by rw [ht,hBN]
    _ = _ := by
      simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,
        Matrix.smul_mul,← mul_assoc]
      abel

theorem moving_constant_cross (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (l m dl dm : K) (hl : (refR b l).det≠0) (h : Fin 4) :
    CommutatorIdentities.cross (movingR b m dm) (movingJ0 b l dl)
      (dj (R b.physical h) 0)=0 := by
  unfold CommutatorIdentities.cross
  rw [moving_constant_products b u hδ hR hO l m dl dm hl h,sub_self]

/-- Exact expansion on the left channel: no first-order constant
term is lost when passing from the actual physical cross expression
to the nine-coefficient representation used by reduceJet. -/
theorem raw_left_eval (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hl : (refR b l).det≠0)
    (h : Fin 2) (c d : DualNumber K) (i j : Fin 8) :
    (CommutatorIdentities.cross
      (ringAffine (movingEvenAffine b p m l true) c d)
      (ringAffine (movingInverseAffine b p l m false) c d)
      (ringAffine (movingOddAffine b p l m h) c d)) i j=
      CubicReduction.eval (movingRaw b p l m h 0 i j) c d := by
  rw [ringComm_expand]
  have hz := moving_constant_cross b u hδ hR hO l m
    (rootDot p l m) (rootDot p m l) hl (ActualNumerators.oddIndex h)
  have he : ((movingEvenAffine b p m l true 0)*
      (movingInverseAffine b p l m false 0)*(movingOddAffine b p l m h 0)-
      (movingOddAffine b p l m h 0)*(movingInverseAffine b p l m false 0)*
      (movingEvenAffine b p m l true 0))=0 := by
    exact hz
  rw [he]
  simp [movingRaw]

/-- The right channel uses the same raw coefficient convention;
the root order is reversed but the monomial coordinates are not. -/
theorem raw_right_eval (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p l m : K) (hm : (refR b m).det≠0)
    (h : Fin 2) (c d : DualNumber K) (i j : Fin 8) :
    (CommutatorIdentities.cross
      (ringAffine (movingEvenAffine b p l m false) c d)
      (ringAffine (movingInverseAffine b p m l true) c d)
      (ringAffine (movingOddAffine b p l m h) c d)) i j=
      CubicReduction.eval (movingRaw b p l m h 1 i j) c d := by
  rw [ringComm_expand]
  have hz := moving_constant_cross b u hδ hR hO m l
    (rootDot p m l) (rootDot p l m) hm (ActualNumerators.oddIndex h)
  have he : ((movingEvenAffine b p l m false 0)*
      (movingInverseAffine b p m l true 0)*(movingOddAffine b p l m h 0)-
      (movingOddAffine b p l m h 0)*(movingInverseAffine b p m l true 0)*
      (movingEvenAffine b p l m false 0))=0 := by
    exact hz
  rw [he]
  simp [movingRaw]

end
end Brent.Paper2.Nonlinear.Receiving.Agent40CrossDerivative
