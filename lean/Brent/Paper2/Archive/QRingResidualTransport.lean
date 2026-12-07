import Brent.Paper2.Archive.QRingTransportFactors
import Brent.Paper2.Ambient.FundamentalMatrix
import Brent.Paper2.Archive.Transport.TensorCertified

/-! Actual off-shell sixth-line transport of the 512-equation
residual ideal. The initial tuple need not satisfy the equations.
All identities hold over a commutative Q-algebra, so nilpotent
deformations and universal formal parameters are allowed. -/
namespace Brent.Paper2.Archive.QRingResidualTransport
open SparseRat TransportCheck QRingTransportFlow QRingTransportFactors
open Brent.Paper2.Ambient QSeriesRational PowerSeries
open scoped BigOperators

variable {K : Type*} [CommRing K] [Algebra Rat K]

noncomputable def operator (d : Data) (f : Rat →+* K) (x : Base K) :
    Matrix Equation Equation (Series K) :=
  fun e e' => ∑ m : Fin 3,∑ j : Fin 8,
    if replaceMode e m j=e' then velocity d f x (modeIdx e m j) else 0

theorem operator_apply (d : Data) (f : Rat →+* K) (x : Base K)
    (r : Equation → Series K) :
    (operator d f x).mulVec r=tensorField d f x r := by
  funext e
  simp only [operator,Matrix.mulVec,dotProduct,Finset.sum_mul,tensorField]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (replaceMode e m j)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

noncomputable def residual (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (e : Equation) : Series K :=
  tensor z e-scaledTensor d f x e

theorem residual_derivative (d : Data) (f : Rat →+* K) (x : Base K)
    (cert : ∀ e, check (transportError d e)=true)
    (hx : ∀ i,(x i).derivativeFun=baseField d f x i)
    (hu : IsUnit (constantCoeff (denominator d f x)))
    (z : Factors K) (hz : ∀ s,(z s).derivativeFun=factorField d f x z s)
    (e : Equation) :
    (residual d f x z e).derivativeFun=(operator d f x).mulVec (residual d f x z) e := by
  change PowerSeries.derivative K (tensor z e-scaledTensor d f x e)=_
  rw [map_sub]
  change (tensor z e).derivativeFun-(scaledTensor d f x e).derivativeFun=_
  rw [factor_tensor_derivative d f x z hz,tensor_flow d f x cert hx hu,
    ← operator_apply,← operator_apply]
  exact (congrFun
    (Matrix.mulVec_sub (operator d f x) (tensor z) (scaledTensor d f x)) e).symm

theorem residual_ideal (d : Data) (f : Rat →+* K) (x : Base K)
    (cert : ∀ e,check (transportError d e)=true)
    (hx : ∀ i,(x i).derivativeFun=baseField d f x i)
    (hu : IsUnit (constantCoeff (denominator d f x)))
    (z : Factors K) (hz : ∀ s,(z s).derivativeFun=factorField d f x z s)
    (a : Slot → K) (ha : ∀ s,coeff 0 (z s)=a s) :
    Closure.equationsIdeal (residual d f x z)=
      Closure.equationsIdeal (fun e => C ((∑ s : Fin 16,
        a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2))-
        coeff 0 (scaledTensor d f x e))) := by
  apply FundamentalMatrix.ideal_transport (operator d f x)
  · intro e
    rw [residual,map_sub,tensor_initial z a ha]
  · exact residual_derivative d f x cert hx hu z hz

theorem actual_residual_ideal (f : Rat →+* K) (x : Base K)
    (hx : ∀ i,(x i).derivativeFun=baseField ActualTransport.actual f x i)
    (hu : IsUnit (constantCoeff (denominator ActualTransport.actual f x)))
    (z : Factors K)
    (hz : ∀ s,(z s).derivativeFun=factorField ActualTransport.actual f x z s)
    (a : Slot → K) (ha : ∀ s,coeff 0 (z s)=a s) :
    Closure.equationsIdeal (residual ActualTransport.actual f x z)=
      Closure.equationsIdeal (fun e => C ((∑ s : Fin 16,
        a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2))-
        coeff 0 (scaledTensor ActualTransport.actual f x e))) :=
  residual_ideal _ f x ActualTransport.transportChecks hx hu z hz a ha

end Brent.Paper2.Archive.QRingResidualTransport
