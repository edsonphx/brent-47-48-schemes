import Brent.Paper2.Nonlinear.CompanionPolarReduction
import Brent.Paper2.Nonlinear.QuadraticTangentReduction

/-! Two source scalars for the original tangent numerator. The six
coefficients are extracted from the original quadratic reference words;
no source variable, physical matrix, or ordered root is specialized. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentSourceResiduals

open PhysicalSource CubicBalance SourceAffineBinding SourceAlternating
open ActualAffineInverse ActualOddRulingDegree ActualDonorDivision
open ActualDonorCancellation TangentPolynomialCertificate
open TangentPolarReduction TangentBezoutCertificate LeftScalar3
open PhysicalReference (weightedZ rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def gramTerm (b : GraphBase K) : Fin 3 → M8 (K:=K) :=
  ![gramZero b,gramLinear b,gramQuadratic b]

def weightedTerm (b : GraphBase K) : Fin 3 → M8 (K:=K) :=
  ![R b.physical 0*padj (weightedZ b)*(R b.physical 0).transpose,
    R b.physical 0*padj (weightedZ b)*(R b.physical 1).transpose+
      R b.physical 1*padj (weightedZ b)*(R b.physical 0).transpose,
    R b.physical 1*padj (weightedZ b)*(R b.physical 1).transpose]

def polarTerm (b : GraphBase K) (y : K) (i : Fin 3) : K :=
  (polarCoefficient b y (receiverPart (EtaArchive.actualSource b))
    (padj (gramTerm b i)) (padj (weightedTerm b i))) 0 0

def coefficients (b : GraphBase K) (h : Fin 2) (i : Fin 3) : K :=
  if h=0 then polarTerm b 0 i else polarTerm b 1 i-polarTerm b 0 i

def bracketTerm (b : GraphBase K) (h : Fin 2) : K :=
  (bracket (padj (weightedZ b)*Lrow b h)
    (receiverPart (EtaArchive.actualSource b) 0)
    (receiverPart (EtaArchive.actualSource b) 1)) 0 0

def constantResidual (b : GraphBase K) : K :=
  QuadraticTangentReduction.constantResidual (coefficients b)
    (bracketTerm b 0) (bracketTerm b 1) (rulingRatio b) ((-cg b.physical-b.A*rulingRatio b))

def linearResidual (b : GraphBase K) : K :=
  QuadraticTangentReduction.linearResidual (coefficients b)
    (bracketTerm b 0) (bracketTerm b 1) (rulingRatio b) ((-cg b.physical-b.A*rulingRatio b))

theorem donorCoefficient_affine (b : GraphBase K) (y : K) (h : Fin 2) :
    donorCoefficient b y h=donorCoefficient b 0 h+
      y • (donorCoefficient b 1 h-donorCoefficient b 0 h) := by
  simp only [donorCoefficient,add_smul,zero_smul,one_smul,zero_add,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,smul_add,smul_sub]
  module

theorem fixedV_affine (b : GraphBase K) (y : K) (h : Fin 2) :
    CrossComplement.fixedV b y h=CrossComplement.fixedV b 0 h+
      y • (CrossComplement.fixedV b 1 h-CrossComplement.fixedV b 0 h) := by
  simp only [CompanionPolarReduction.fixedV_expansion,
    zero_add,add_smul,one_smul,smul_add,smul_sub]
  module

theorem polarCoefficient_affine (b : GraphBase K) (y : K)
    (A : Fin 2 → M8 (K:=K)) (G Z : M8 (K:=K)) :
    polarCoefficient b y A G Z=polarCoefficient b 0 A G Z+
      y • (polarCoefficient b 1 A G Z-polarCoefficient b 0 A G Z) := by
  have hD := donorCoefficient_affine b y
  have hV := fixedV_affine b y
  simp only [polarCoefficient,hD,hV,Matrix.mul_add,Matrix.mul_sub,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub]
  module

theorem polarTerm_affine (b : GraphBase K) (y : K) (i : Fin 3) :
    polarTerm b y i=polarTerm b 0 i+
      y*(polarTerm b 1 i-polarTerm b 0 i) := by
  simpa only [polarTerm,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul] using congrArg
      (fun M : M8 (K:=K) => M 0 0)
      (polarCoefficient_affine b y (receiverPart (EtaArchive.actualSource b))
        (padj (gramTerm b i)) (padj (weightedTerm b i)))

theorem polarWord_value (b : GraphBase K) (l m : K) :
    (polarWord b l m (receiverPart (EtaArchive.actualSource b))) 0 0=
      QuadraticTangentReduction.value (coefficients b) l m := by
  rw [polarWord_expansion]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  change polarTerm b m 0+l*polarTerm b m 1+l^2*polarTerm b m 2=_
  rw [polarTerm_affine b m 0,polarTerm_affine b m 1,polarTerm_affine b m 2]
  simp only [QuadraticTangentReduction.value,coefficients,
    show (1 : Fin 2)≠0 by decide,if_pos rfl,if_false,smul_eq_mul]
  ring

theorem bracket_value (b : GraphBase K) (l : K) :
    (bracket (padj (weightedZ b)*Lfull b l)
      (receiverPart (EtaArchive.actualSource b) 0)
      (receiverPart (EtaArchive.actualSource b) 1)) 0 0=
        bracketTerm b 0+l*bracketTerm b 1 := by
  rw [Lfull_affine]
  simp only [bracketTerm,bracket,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

/-- The original cleared numerator depends on only two source scalars
once the original bilinear relation between its roots is imposed. -/
theorem cleared_factor (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v))
    (hroot : l+m+rulingRatio b*l*m=(-cg b.physical-b.A*rulingRatio b)) :
    clearedCertificate b l m 0 0=
      pg b l*(m-l)*(constantResidual b+m*linearResidual b) := by
  have hc := congrArg (fun M : M4 (K:=K) => M 0 0)
    (CompanionPolarReduction.companion_polar b u l m
      hd href hr he hl hm v hv)
  change (polar (padj (Gfull b l)*Lfull b l)
    (receiverPart (EtaArchive.actualSource b)) (resolvedNumerator b m l)) 0 0=
      pg b l*(polarWord b m m (receiverPart (EtaArchive.actualSource b))) 0 0 at hc
  have hs := congrArg (fun M : M8 (K:=K) => M 0 0)
    (same_reference_polar b u l m (receiverPart (EtaArchive.actualSource b))
      hd href hr he hl)
  change (polar (padj (Gfull b l)*Lfull b l)
    (receiverPart (EtaArchive.actualSource b)) (resolvedNumerator b l m)) 0 0=
      pg b l*(polarWord b l m (receiverPart (EtaArchive.actualSource b))) 0 0 at hs
  have hf := QuadraticTangentReduction.cleared_factor
    (coefficients b) (bracketTerm b 0) (bracketTerm b 1)
    (rulingRatio b) ((-cg b.physical-b.A*rulingRatio b)) l m
  rw [hroot,sub_self,zero_smul,add_zero] at hf
  change (1+rulingRatio b*m)*((m-l)*(bracketTerm b 0+l*bracketTerm b 1)+
      QuadraticTangentReduction.value (coefficients b) l m)-
    (1+rulingRatio b*l)*QuadraticTangentReduction.value (coefficients b) m m=
      (m-l)*(constantResidual b+m*linearResidual b) at hf
  unfold clearedCertificate
  dsimp only
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [hs,hc,bracket_value,polarWord_value,polarWord_value]
  unfold rulingD
  linear_combination pg b l*hf

/-- Two opposite root orders determine both remaining source scalars.
Only the original reference Pfaffians and root separation are cancelled. -/
theorem residuals_zero_of_two_orders (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l m : K)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v))
    (hroot : l+m+rulingRatio b*l*m=(-cg b.physical-b.A*rulingRatio b)) (hne : l≠m)
    (hleft : clearedCertificate b l m 0 0=0)
    (hright : clearedCertificate b m l 0 0=0) :
    constantResidual b=0 ∧ linearResidual b=0 := by
  have hp (x : K) (hx : (shift (X b) x).det≠0) : pg b x≠0 := by
    have hL : (Lfull b x).det≠0 := by
      rw [Lfull,PhysicalReference.reference_linear b u.physical hd x,Matrix.det_mul]
      exact mul_ne_zero href hx
    exact pfG_ne b x
      (TangentReferenceNormalization.receiving_shift_unit b u.physical x hd href hx) hL 0
  have hswap : m+l+rulingRatio b*m*l=(-cg b.physical-b.A*rulingRatio b) := by
    calc
      _ = l+m+rulingRatio b*l*m := by ring
      _ = _ := hroot
  rw [cleared_factor b u l m hd href hr he hl hm v hv hroot] at hleft
  rw [cleared_factor b u m l hd href hr he hm hl v hv hswap] at hright
  have h1 : constantResidual b+m*linearResidual b=0 :=
    (mul_eq_zero.mp hleft).resolve_left
      (mul_ne_zero (hp l hl) (sub_ne_zero.mpr hne.symm))
  have h2 : constantResidual b+l*linearResidual b=0 :=
    (mul_eq_zero.mp hright).resolve_left
      (mul_ne_zero (hp m hm) (sub_ne_zero.mpr hne))
  have hdiff : (m-l)*linearResidual b=0 := by linear_combination h1-h2
  have hz : linearResidual b=0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne.symm)
  exact ⟨by simpa only [hz,mul_zero,add_zero] using h1,hz⟩

/-- Vanishing of the two source scalars transfers to every original
ordered-root pair satisfying the same physical ruling equation. -/
theorem cleared_zero_of_residuals (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l m : K)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic (block (X b) 0) v))
    (hroot : l+m+rulingRatio b*l*m= -cg b.physical-b.A*rulingRatio b)
    (hc : constantResidual b=0) (hdiff : linearResidual b=0) :
    clearedCertificate b l m 0 0=0 := by
  rw [cleared_factor b u l m hd href hr he hl hm v hv hroot,hc,hdiff]
  simp

end
end Brent.Paper2.Nonlinear.Receiving.TangentSourceResiduals
