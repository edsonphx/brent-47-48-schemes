import Brent.Paper2.Nonlinear.AffineReceivingNormalization
import Brent.Paper2.Nonlinear.PhysicalWeightedInverse
import Brent.Paper2.Residual.ActualReceiverBlockCertificate
import Brent.Paper2.Residual.RelativeSpectralCoordinates

/-! Apply the sparse inverse-factor normalization to the *actual*
four physical affine pencils. The base, source coefficients, reference
and chosen formal receiving root are unchanged. All formulas hold at
an arbitrary value of the last pencil coordinate; only the last
binding specializes to the original formal root.

This removes the common left factor Q from the donor terms and
cancels the two mixed odd terms exactly. The normalized odd correction
uses the single physical multiplier u*(x*p0-a*p1), with no division
by that multiplier or either ruling coefficient. It is not a claim
that the remaining commutator entries vanish.
-/
namespace Brent.Paper2.Nonlinear.ActualAffineReceivingNormalization
open Residual Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualSource actualInput)
open ActualReceiverRemainder (M ev left value scalar)
open ActualReceiverAffine (N)
noncomputable section

local notation "g" => movingBase
local notation "v" => actualInput
local notation "p₀" => ActualOddElimination.p g 0
local notation "p₁" => ActualOddElimination.p g 1
local notation "Rsrc" => PhysicalSource.R g.physical
local notation "Dsrc" => PhysicalSource.D g.physical
local notation "Bsrc" => ActualOddElimination.B g

/-- The modular and rational anchors are not used to prove a zero.
Here the exact rational anchor is used only to certify a unit. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Q_anchor_nonzero : (Receiving.Q anchorBase).det ≠ 0 := by
  decide +kernel

theorem Q_nonzero : (Receiving.Q g).det ≠ 0 :=
  PhysicalWeightedInverse.Q_nonzero g
    (ActualReflectedTarget.graphOpen g RelativeGraphSource.moving_marked)
    RelativeActualPair.donor_det_nonzero
    (RelativeGraphSource.ne_of_regular RelativeMovingRegular.r_regular (by decide))
    ActualOddElimination.etaDen_nonzero

def qInv : M := inv (Receiving.Q g)
def xInv : M := qInv * Receiving.X g
def correction : M := p₀ • qInv - p₁ • xInv

theorem qInv_left : qInv * Receiving.Q g = 1 :=
  inv_left _ Q_nonzero

theorem qInv_right : Receiving.Q g * qInv = 1 :=
  inv_right _ Q_nonzero

theorem evenS_formula :
    ReceiverAffine.evenS g v.u v.a =
      Receiving.Q g + v.u • (p₀ • (1 : M) - p₁ • Receiving.X g) := by
  rw [ReceiverAffine.evenS, Receiving.S, cache_eq]
  rfl

/-- All four pencils use this same normalized moving left multiplier. -/
theorem multiplier_exact :
    qInv * ReceiverAffine.evenS g v.u v.a =
      1 + v.u • correction := by
  rw [evenS_formula]
  exact AffineReceivingNormalization.multiplier qInv (Receiving.Q g)
    (Receiving.X g) xInv v.u p₀ p₁ qInv_left rfl

def evenZero (x : K) : M :=
  Rsrc 0 + v.u • (correction * Rsrc 0) + v.a • Dsrc 0 +
    (v.a * (-PhysicalSource.cg g.physical - v.u*p₁) +
      x*(v.u*p₀-g.A)) • Dsrc 1

def evenOne (x : K) : M :=
  Rsrc 1 + v.u • (correction * Rsrc 1) +
    x • Dsrc 0 - v.a • Dsrc 1

def oddWeight (x : K) : K :=
  ReceiverAffine.q0 g v.a + x*ReceiverAffine.q1 g

def oddNormal (x : K) (h : Fin 2) : M :=
  oddWeight x • (Rsrc (ActualNumerators.oddIndex h) +
    v.u • (correction * Rsrc (ActualNumerators.oddIndex h))) +
  v.a • Bsrc 0 h + x • Bsrc 2 h +
    (v.u*(x*p₀-v.a*p₁)) • (xInv * Bsrc 0 h + qInv * Bsrc 2 h)

theorem affine_at (h : Fin 4) (x : K) :
    (N h).map (Polynomial.evalRingHom x) =
      ReceiverAffine.A g v.u v.a h + x • ReceiverAffine.C g v.u v.a h :=
  ReceiverAffine.eval_P g v.u v.a x h

theorem even_zero_at (x : K) :
    qInv * (N 0).map (Polynomial.evalRingHom x) = evenZero x := by
  have he :
      ReceiverAffine.A g v.u v.a 0 + x • ReceiverAffine.C g v.u v.a 0 =
      (Receiving.Q g + v.u • (p₀ • (1 : M)-p₁ • Receiving.X g))*Rsrc 0 +
      Receiving.Q g * (v.a • Dsrc 0 +
        (v.a * (-PhysicalSource.cg g.physical-v.u*p₁) +
          x*(v.u*p₀-g.A)) • Dsrc 1) := by
    simp only [ReceiverAffine.A, ReceiverAffine.C, if_pos rfl,
      ReceiverAffine.t0, ReceiverAffine.t1, evenS_formula,
      Matrix.mul_add, Matrix.mul_smul, smul_smul, add_smul]
    module
  rw [affine_at, he]
  exact AffineReceivingNormalization.even_zero qInv (Receiving.Q g)
    (Receiving.X g) xInv (Rsrc 0) (Dsrc 0) (Dsrc 1)
    v.u p₀ p₁ v.a x (PhysicalSource.cg g.physical) g.A qInv_left rfl

theorem even_one_at (x : K) :
    qInv * (N 1).map (Polynomial.evalRingHom x) = evenOne x := by
  have he :
      ReceiverAffine.A g v.u v.a 1 + x • ReceiverAffine.C g v.u v.a 1 =
      (Receiving.Q g + v.u • (p₀ • (1 : M)-p₁ • Receiving.X g))*Rsrc 1 +
      Receiving.Q g * (x • Dsrc 0 - v.a • Dsrc 1) := by
    simp only [ReceiverAffine.A, ReceiverAffine.C,
      show (1 : Fin 4) ≠ 0 by decide, if_false, if_pos rfl,
      evenS_formula, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      smul_smul]
    abel
  rw [affine_at, he]
  exact AffineReceivingNormalization.even_one qInv (Receiving.Q g)
    (Receiving.X g) xInv (Rsrc 1) (Dsrc 0) (Dsrc 1)
    v.u p₀ p₁ v.a x qInv_left rfl

/-- Expand the exact two odd affine coefficients before normalization.
In particular the last term contains the actual moving X multiplier. -/
theorem odd_expansion (x : K) (h : Fin 2) :
    ReceiverAffine.odd0 g v.u v.a h +
      x • ReceiverAffine.odd1 g v.u v.a h =
    oddWeight x •
      ((Receiving.Q g + v.u • (p₀ • (1 : M)-p₁ • Receiving.X g)) *
        Rsrc (ActualNumerators.oddIndex h)) +
    (Receiving.Q g + v.u • (p₀ • (1 : M)-p₁ • Receiving.X g)) *
      (v.a • Bsrc 0 h + x • Bsrc 2 h) +
    v.u • ((x • Receiving.X g-v.a • (1 : M)) *
      (p₀ • Bsrc 0 h + p₁ • Bsrc 2 h)) := by
  simp only [ReceiverAffine.odd0, ReceiverAffine.odd1,
    ReceiverAffine.combination, oddWeight, evenS_formula,
    Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_add,
    smul_sub, smul_smul, add_smul, sub_smul]
  module

theorem odd_at (x : K) (h : Fin 2) :
    qInv * (N (ActualNumerators.oddIndex h)).map
      (Polynomial.evalRingHom x) = oddNormal x h := by
  have he :
      ReceiverAffine.A g v.u v.a (ActualNumerators.oddIndex h) +
        x • ReceiverAffine.C g v.u v.a (ActualNumerators.oddIndex h) =
      ReceiverAffine.odd0 g v.u v.a h +
        x • ReceiverAffine.odd1 g v.u v.a h := by
    fin_cases h <;> rfl
  rw [affine_at, he, odd_expansion]
  exact AffineReceivingNormalization.odd qInv (Receiving.Q g)
    (Receiving.X g) xInv (Rsrc (ActualNumerators.oddIndex h))
    (Bsrc 0 h) (Bsrc 2 h) v.u p₀ p₁ v.a x (oddWeight x) qInv_left rfl

def normalAt (x : K) (h : Fin 4) : M :=
  if h=0 then evenZero x else if h=1 then evenOne x else
    oddNormal x (if h=2 then 0 else 1)

theorem normal_at (x : K) (h : Fin 4) :
    qInv * (N h).map (Polynomial.evalRingHom x) = normalAt x h := by
  fin_cases h
  · exact even_zero_at x
  · exact even_one_at x
  · exact odd_at x 0
  · exact odd_at x 1

theorem odd_weight_actual : oddWeight v.b = Receiving.qo actualSource v :=
  (ReceiverAffine.qo_affine g v).symm

/-- Binding to the original formal root and original receiving slice.
No zero, auxiliary root, or change of formal parameters is assumed. -/
theorem normal_actual (h : Fin 4) :
    normalAt v.b h = scalar h • ((qInv*left)*value h) := by
  rw [← normal_at v.b h]
  change qInv * ((N h).map ev) = _
  rw [ActualReceiverRemainder.N_value, Matrix.mul_smul, ← mul_assoc]

/-- The common normalization is reversible on every pencil. -/
theorem recover_original (x : K) (h : Fin 4) :
    Receiving.Q g * normalAt x h = (N h).map (Polynomial.evalRingHom x) := by
  rw [← normal_at x h, ← mul_assoc, qInv_right, one_mul]

end
end Brent.Paper2.Nonlinear.ActualAffineReceivingNormalization
