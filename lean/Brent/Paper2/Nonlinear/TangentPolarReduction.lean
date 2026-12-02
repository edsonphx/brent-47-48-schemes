import Brent.Paper2.Nonlinear.TangentGramCoefficients
import Brent.Paper2.Nonlinear.PhysicalTangentSandwich
import Brent.Paper2.Nonlinear.NormalizedDonorQuotient

/-! Quadratic reduction of the original same-reference tangent polar.
The two contractions use the actual donor quotient and the original
receiving reference. The full Gram Pfaffian is retained, including
when the receiving reference is singular. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentPolarReduction

open PhysicalSource SourceAffineBinding SourceAlternating
open ActualDonorDivision ActualDonorCancellation ActualAffineInverse
open ActualOddRulingDegree TangentPolynomialCertificate LeftScalar3
open PhysicalReference (refR weightedZ)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original polynomial donor coefficient is the weighted actual
donor quotient. This is the existing exact division identity, before
introducing any receiving inverse. -/
theorem donorCoefficient_factor (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (y : K) (h : Fin 2)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0) :
    donorCoefficient b y h=Lrow b 1*Q b*V b y h := by
  calc
    _ = Lrow b 1*(X b*(y • Ba b h-Bc b h)+
        (y+cg b.physical) • Bc b h-b.A • Ba b h) := by
      rw [donorCoefficient,Lrow_X b u.physical hd]
      simp only [Matrix.mul_add,Matrix.mul_sub,mul_assoc]
      abel
    _ = Lrow b 1*(Q b*V b y h) := by rw [Q_V b u hd href hr he]
    _ = _ := (mul_assoc _ _ _).symm

theorem resolved_left (b : GraphBase K) (u : UnitOpen b.physical)
    (x y : K) (h : Fin 2) :
    (padj (Gfull b x)*Lfull b x)*resolvedNumerator b x y h=
      pg b x • (padj (Gfull b x)*donorCoefficient b y h) := by
  calc
    _ = ((padj (Gfull b x)*Lfull b x)*
        (refR b x*padj (Gfull b x)))*donorCoefficient b y h := by
      simp only [resolvedNumerator,mul_assoc]
    _ = _ := by
      rw [PhysicalTangentSandwich.middle_receiver_product b u x,Matrix.smul_mul]

/-- The right contraction uses only the original normalized donor
commutation; Q and the receiving reference are never inverted. -/
theorem resolved_right (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (x y : K) (h : Fin 2)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hx : (shift (X b) x).det≠0) :
    resolvedNumerator b x y h*(padj (Gfull b x)*Lfull b x)=
      pg b x • (CrossComplement.fixedV b y h*padj (Om b.physical)*
        padj (refR b x*padj (weightedZ b)*(refR b x).transpose)) := by
  rw [resolvedNumerator,donorCoefficient_factor b u y h hd href hr he]
  have hdelta := ActualDonorUnits.delta_of_reference b.physical u.physical hd
  have hc := ActualRulingRatio.cgDen_ne b u
  simpa only [CrossComplement.fixedV] using
    PhysicalTangentSandwich.right_contraction b u.physical x hd hc hx (V b y h)
      (CrossComplement.fixedV_commute b u.physical hdelta y h).symm

/-- A linear expression in the two quadratic reference words. -/
def polarCoefficient (b : GraphBase K) (y : K)
    (A : Fin 2 → M8 (K:=K)) (G Z : M8 (K:=K)) : M8 (K:=K) :=
  A 0*G*donorCoefficient b y 1+
    CrossComplement.fixedV b y 0*padj (Om b.physical)*Z*A 1-
  A 1*G*donorCoefficient b y 0-
    CrossComplement.fixedV b y 1*padj (Om b.physical)*Z*A 0

def polarWord (b : GraphBase K) (x y : K)
    (A : Fin 2 → M8 (K:=K)) : M8 (K:=K) :=
  polarCoefficient b y A (padj (Gfull b x))
    (padj (refR b x*padj (weightedZ b)*(refR b x).transpose))

theorem polarCoefficient_add_smul (b : GraphBase K) (y c : K)
    (A : Fin 2 → M8 (K:=K)) (G H Z W : M8 (K:=K)) :
    polarCoefficient b y A (G+c • H) (Z+c • W)=
      polarCoefficient b y A G Z+c • polarCoefficient b y A H W := by
  simp only [polarCoefficient,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub]
  module

/-- The exact remaining word is quadratic in x. Its coefficients are
the original source matrices, with y and the odd receiver pair fixed. -/
theorem polarWord_expansion (b : GraphBase K) (x y : K)
    (A : Fin 2 → M8 (K:=K)) :
    polarWord b x y A=
      polarCoefficient b y A (padj (TangentBezoutCertificate.gramZero b))
        (padj (R b.physical 0*padj (weightedZ b)*(R b.physical 0).transpose))+
      x • polarCoefficient b y A (padj (TangentBezoutCertificate.gramLinear b))
        (padj (R b.physical 0*padj (weightedZ b)*(R b.physical 1).transpose+
          R b.physical 1*padj (weightedZ b)*(R b.physical 0).transpose))+
      x^2 • polarCoefficient b y A (padj (TangentBezoutCertificate.gramQuadratic b))
        (padj (R b.physical 1*padj (weightedZ b)*(R b.physical 1).transpose)) := by
  rw [polarWord,TangentBezoutCertificate.adjugate_expansion,
    PhysicalTangentSandwich.quadratic_expansion,
    polarCoefficient_add_smul,polarCoefficient_add_smul]

/-- The same-reference polar has its full original Gram Pfaffian as a
factor. No receiving determinant or source-Q regularity is required. -/
theorem same_reference_polar (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (x y : K)
    (A : Fin 2 → M8 (K:=K))
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hx : (shift (X b) x).det≠0) :
    polar (padj (Gfull b x)*Lfull b x) A (resolvedNumerator b x y)=
      pg b x • polarWord b x y A := by
  let J := padj (Gfull b x)*Lfull b x
  have hl (h : Fin 2) :
      J*resolvedNumerator b x y h=
        pg b x • (padj (Gfull b x)*donorCoefficient b y h) :=
    resolved_left b u.physical x y h
  have hright (h : Fin 2) :
      resolvedNumerator b x y h*J=
        pg b x • (CrossComplement.fixedV b y h*padj (Om b.physical)*
          padj (refR b x*padj (weightedZ b)*(refR b x).transpose)) :=
    resolved_right b u x y h hd href hr he hx
  change polar J A (resolvedNumerator b x y)=_
  calc
    _ = A 0*(J*resolvedNumerator b x y 1)-
        (resolvedNumerator b x y 1*J)*A 0+
        (resolvedNumerator b x y 0*J)*A 1-
        A 1*(J*resolvedNumerator b x y 0) := by
      simp only [polar,bracket]
      noncomm_ring
    _ = _ := by
      rw [hl 1,hright 1,hright 0,hl 0]
      simp only [polarWord,polarCoefficient,Matrix.mul_smul,Matrix.smul_mul,
        smul_add,smul_sub,mul_assoc]
      module

/-- This is the original cleared certificate with only its first polar
term reduced. The companion-reference term remains explicit. -/
theorem clearedCertificate_reduction (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l m : K)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (i j : Fin 8) :
    clearedCertificate b l m i j=
      ((pg b l*rulingD (PhysicalReference.rulingRatio b) m) •
        ((m-l) • bracket (padj (weightedZ b)*Lfull b l)
          (receiverPart (EtaArchive.actualSource b) 0)
          (receiverPart (EtaArchive.actualSource b) 1)+
        polarWord b l m (receiverPart (EtaArchive.actualSource b)))-
      rulingD (PhysicalReference.rulingRatio b) l •
        polar (padj (Gfull b l)*Lfull b l)
          (receiverPart (EtaArchive.actualSource b)) (resolvedNumerator b m l)) i j := by
  unfold clearedCertificate
  dsimp only
  rw [same_reference_polar b u l m _ hd href hr he hl]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul]
  ring

end
end Brent.Paper2.Nonlinear.Receiving.TangentPolarReduction
