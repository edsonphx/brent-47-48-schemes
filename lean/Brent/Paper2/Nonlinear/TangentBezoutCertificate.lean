import Brent.Paper2.Nonlinear.TangentPolynomialCertificate
import Brent.Paper2.Nonlinear.MatrixCubicBezoutian

/-! Source coefficient binding for the symmetric odd tangent numerator.

All coefficients below are made from the original receiving rows and
the original boundary donors. The ordered roots are unchanged. The
weighted donor difference is affine in their product on the original
ruling relation; no root-separation denominator is introduced. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentBezoutCertificate

open PhysicalSource SourceAlternating SourceAffineBinding ActualDonorDivision
open ActualDonorCancellation ActualAffineInverse ActualOddRulingDegree
open TangentPolynomialCertificate LeftScalar3
open PhysicalReference (refR weightedZ rulingRatio)
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def gramZero (b : GraphBase F) : M8 (K:=F) :=
  Lrow b 0*R b.physical 0

def gramLinear (b : GraphBase F) : M8 (K:=F) :=
  Lrow b 0*R b.physical 1+Lrow b 1*R b.physical 0

def gramQuadratic (b : GraphBase F) : M8 (K:=F) :=
  Lrow b 1*R b.physical 1

def receiverAdjugateZero (b : GraphBase F) : M8 (K:=F) :=
  R b.physical 0*padj (gramZero b)

def receiverAdjugateLinear (b : GraphBase F) : M8 (K:=F) :=
  R b.physical 0*padj (gramLinear b)+R b.physical 1*padj (gramZero b)

def receiverAdjugateQuadratic (b : GraphBase F) : M8 (K:=F) :=
  R b.physical 0*padj (gramQuadratic b)+R b.physical 1*padj (gramLinear b)

def receiverAdjugateCubic (b : GraphBase F) : M8 (K:=F) :=
  R b.physical 1*padj (gramQuadratic b)

def middleZero (b : GraphBase F) : M8 (K:=F) :=
  padj (gramZero b)*Lrow b 0

def middleLinear (b : GraphBase F) : M8 (K:=F) :=
  padj (gramZero b)*Lrow b 1+padj (gramLinear b)*Lrow b 0

def middleQuadratic (b : GraphBase F) : M8 (K:=F) :=
  padj (gramLinear b)*Lrow b 1+padj (gramQuadratic b)*Lrow b 0

def middleCubic (b : GraphBase F) : M8 (K:=F) :=
  padj (gramQuadratic b)*Lrow b 1

def pfaffianZero (b : GraphBase F) : F :=
  pf (block (gramZero b) 0)

def pfaffianLinear (b : GraphBase F) : F :=
  mixed (block (gramZero b) 0) (block (gramLinear b) 0)

def pfaffianQuadratic (b : GraphBase F) : F :=
  pf (block (gramLinear b) 0)+
    mixed (block (gramZero b) 0) (block (gramQuadratic b) 0)

def pfaffianCubic (b : GraphBase F) : F :=
  mixed (block (gramLinear b) 0) (block (gramQuadratic b) 0)

def pfaffianQuartic (b : GraphBase F) : F :=
  pf (block (gramQuadratic b) 0)

def donorZero (b : GraphBase F) (h : Fin 2) : M8 (K:=F) :=
  -(Lrow b 0*Bc b h)+
    Lrow b 1*(cg b.physical • Bc b h-b.A • Ba b h)

def donorLinear (b : GraphBase F) (h : Fin 2) : M8 (K:=F) :=
  Lrow b 0*Ba b h+Lrow b 1*Bc b h

def rulingSum (b : GraphBase F) : F :=
  -cg b.physical-b.A*rulingRatio b

def bezoutZero (b : GraphBase F) (h : Fin 2) : M8 (K:=F) :=
  MatrixCubicBezoutian.rulingConstant
    (receiverAdjugateZero b) (receiverAdjugateLinear b)
    (receiverAdjugateQuadratic b) (receiverAdjugateCubic b)
    (donorZero b h) (donorLinear b h) (rulingRatio b) (rulingSum b)

def bezoutLinear (b : GraphBase F) (h : Fin 2) : M8 (K:=F) :=
  MatrixCubicBezoutian.rulingLinear
    (receiverAdjugateZero b) (receiverAdjugateLinear b)
    (receiverAdjugateQuadratic b) (receiverAdjugateCubic b)
    (donorZero b h) (donorLinear b h) (rulingRatio b) (rulingSum b)

theorem gram_expansion (b : GraphBase F) (x : F) :
    Gfull b x=gramZero b+x • gramLinear b+x^2 • gramQuadratic b := by
  change Lfull b x*refR b x=_
  rw [Lfull_affine,refR,cache_eq]
  simp only [gramZero,gramLinear,gramQuadratic,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  module

theorem adjugate_expansion (b : GraphBase F) (x : F) :
    padj (Gfull b x)=padj (gramZero b)+
      x • padj (gramLinear b)+x^2 • padj (gramQuadratic b) := by
  rw [gram_expansion,padj_linear,padj_linear]

theorem receiver_adjugate_expansion (b : GraphBase F) (x : F) :
    refR b x*padj (Gfull b x)=
    MatrixCubicBezoutian.cubic
      (receiverAdjugateZero b) (receiverAdjugateLinear b)
      (receiverAdjugateQuadratic b) (receiverAdjugateCubic b) x := by
  rw [adjugate_expansion,refR,cache_eq]
  simp only [MatrixCubicBezoutian.cubic,receiverAdjugateZero,
    receiverAdjugateLinear,receiverAdjugateQuadratic,receiverAdjugateCubic,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul]
  module

theorem middle_expansion (b : GraphBase F) (x : F) :
    padj (Gfull b x)*Lfull b x=
    MatrixCubicBezoutian.cubic
      (middleZero b) (middleLinear b) (middleQuadratic b) (middleCubic b) x := by
  rw [adjugate_expansion,Lfull_affine]
  simp only [MatrixCubicBezoutian.cubic,middleZero,middleLinear,
    middleQuadratic,middleCubic,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  module

theorem pfaffian_expansion (b : GraphBase F) (x : F) :
    pg b x=pfaffianZero b+x*pfaffianLinear b+x^2*pfaffianQuadratic b+
      x^3*pfaffianCubic b+x^4*pfaffianQuartic b := by
  rw [pg,gram_expansion]
  simp only [block_add,block_smul,pfaffianZero,pfaffianLinear,
    pfaffianQuadratic,pfaffianCubic,pfaffianQuartic,
    pf,entries,SkewProduct.pf,mixed,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

theorem donor_expansion (b : GraphBase F) (y : F) (h : Fin 2) :
    donorCoefficient b y h=donorZero b h+y • donorLinear b h := by
  simp only [donorCoefficient,donorZero,donorLinear,Matrix.mul_add,
    Matrix.mul_sub,Matrix.mul_smul,smul_add,add_smul]
  module

theorem resolved_expansion (b : GraphBase F) (x y : F) (h : Fin 2) :
    resolvedNumerator b x y h=
    MatrixCubicBezoutian.cubic
      (receiverAdjugateZero b) (receiverAdjugateLinear b)
      (receiverAdjugateQuadratic b) (receiverAdjugateCubic b) x*
      (donorZero b h+y • donorLinear b h) := by
  rw [resolvedNumerator,receiver_adjugate_expansion,donor_expansion]

/-- The source numerator uses exactly the original ruling ratio. -/
theorem weighted_difference (b : GraphBase F) (l m : F)
    (hs : l+m=rulingSum b-rulingRatio b*(l*m)) (h : Fin 2) :
    (1+rulingRatio b*m) • resolvedNumerator b l m h-
      (1+rulingRatio b*l) • resolvedNumerator b m l h=
    (l-m) • (bezoutZero b h+(l*m) • bezoutLinear b h) := by
  rw [resolved_expansion,resolved_expansion]
  exact MatrixCubicBezoutian.weighted_difference
    (receiverAdjugateZero b) (receiverAdjugateLinear b)
    (receiverAdjugateQuadratic b) (receiverAdjugateCubic b)
    (donorZero b h) (donorLinear b h) (rulingRatio b) (rulingSum b) l m hs

theorem chart_ruling_sum {b : GraphBase F} {v : Input F} {l m : F}
    (o : ActualCrossReduction.OpenChart b v l m) :
    l+m=rulingSum b-rulingRatio b*(l*m) := by
  have hp : rulingRatio b*ruling b (gauge b) 0=ruling b (gauge b) 1 := by
    exact div_mul_cancel₀ _ o.p0
  unfold rulingSum
  rw [o.sum,o.prod]
  linear_combination v.u*hp

theorem chart_weighted_difference {b : GraphBase F} {v : Input F} {l m : F}
    (o : ActualCrossReduction.OpenChart b v l m) (h : Fin 2) :
    (1+rulingRatio b*m) • resolvedNumerator b l m h-
      (1+rulingRatio b*l) • resolvedNumerator b m l h=
    (l-m) • (bezoutZero b h+(l*m) • bezoutLinear b h) :=
  weighted_difference b l m (chart_ruling_sum o) h

/-- Bilinearity collects the two ordered donor terms before any
root substitution or entrywise expansion. -/
theorem polar_weighted_difference (J : M8 (K:=F))
    (A U V : Fin 2 → M8 (K:=F)) (a d : F) :
    a • polar J A U-d • polar J A V=
      polar J A (fun h => a • U h-d • V h) := by
  simp only [polar,bracket,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub]
  module

/-- The full cleared scalar is one root difference times a single
source Bezoutian. The reference Pfaffian factor is retained exactly. -/
theorem cleared_factor (b : GraphBase F) (l m : F)
    (hs : l+m=rulingSum b-rulingRatio b*(l*m)) (i j : Fin 8) :
    clearedCertificate b l m i j=(l-m)*
      ((polar (padj (Gfull b l)*Lfull b l)
          (receiverPart (EtaArchive.actualSource b))
          (fun h => bezoutZero b h+(l*m) • bezoutLinear b h)-
        (pg b l*(1+rulingRatio b*m)) •
          bracket (padj (weightedZ b)*Lfull b l)
            (receiverPart (EtaArchive.actualSource b) 0)
            (receiverPart (EtaArchive.actualSource b) 1)) i j) := by
  have hw : (fun h => (1+rulingRatio b*m) • resolvedNumerator b l m h-
      (1+rulingRatio b*l) • resolvedNumerator b m l h)=
      fun h => (l-m) • (bezoutZero b h+(l*m) • bezoutLinear b h) :=
    funext (weighted_difference b l m hs)
  unfold clearedCertificate
  dsimp only
  rw [add_sub_assoc,polar_weighted_difference]
  simp only [ActualDonorCancellation.rulingD] at *
  rw [hw,TangentIdentity.polar_right_smul]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end
end Brent.Paper2.Nonlinear.Receiving.TangentBezoutCertificate

namespace Brent.Paper2.Nonlinear.TangentBezoutCertificate

open Receiving Receiving.TangentPolynomialCertificate
open Receiving.TangentBezoutCertificate
open OddRankSource (base firstRoot secondRoot)
noncomputable section
local instance : DecidableEq OddRankSource.K := Classical.decEq _

/-- No alternative source, reference, or formal root is selected by
the symmetric polynomial calculation. -/
theorem marked_ruling_sum :
    firstRoot+secondRoot=
      rulingSum base-PhysicalReference.rulingRatio base*(firstRoot*secondRoot) :=
  chart_ruling_sum (OrderedCoverPhysicalUnits.actual_openChart 0 0)

theorem marked_weighted_difference (h : Fin 2) :
    (1+PhysicalReference.rulingRatio base*secondRoot) •
        resolvedNumerator base firstRoot secondRoot h-
      (1+PhysicalReference.rulingRatio base*firstRoot) •
        resolvedNumerator base secondRoot firstRoot h=
    (firstRoot-secondRoot) •
      (bezoutZero base h+(firstRoot*secondRoot) • bezoutLinear base h) :=
  weighted_difference base firstRoot secondRoot marked_ruling_sum h

end
end Brent.Paper2.Nonlinear.TangentBezoutCertificate
