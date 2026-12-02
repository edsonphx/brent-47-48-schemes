import Brent.Paper2.Nonlinear.Agent93CubicObstructionDiscriminant
import Brent.Paper2.Nonlinear.Agent35CrossComplementDonor

/-! Separate the actual cubic numerator into its receiving-only,
mixed and donor-only parts. The last part is identically zero
over the original source, before any graph-root or ruling
specialization. The actual archived eta enters through Q_V,
not through a compatibility assumption. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualNumerators CubicBalance
open SourceAlternating SourceAffineBinding
open PhysicalReference (weightedZ)
open DonorCompatibility (commute_smul commute_one)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def scalarA (b : GraphBase K) (p : K) : K :=
  (p*cg b.physical+b.A*p^2-1)*Ec b

def receiverPart (b : GraphBase K) (x : K) (h : Fin 2) : M8 :=
  (Lrow b 0+x • Lrow b 1)*R b.physical (oddIndex h)

def donorW (b : GraphBase K) (p x : K) (h : Fin 2) : M8 :=
  rulingD p x • V b 0 h+rulingN b p x • E b h

def donorPart (b : GraphBase K) (p x : K) (h : Fin 2) : M8 :=
  weightedZ b*inv (D b.physical 1)*donorW b p x h

/-- The original physical affine numerator has this exact split.
Both denominator-cleared matrix words use the same weighted Z. -/
theorem rulingF_split (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hl : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (p x : K) (h : Fin 2) :
    rulingF b p x h=scalarA b p • receiverPart b x h+donorPart b p x h := by
  have hZ : weightedZ b*inv (D b.physical 1)=Lrow b 1*Q b := by
    rw [weightedZ,cache_eq]
    change (Lrow b 1*Q b*D b.physical 1)*inv (D b.physical 1)=_
    rw [mul_assoc,inv_right _ hd,mul_one]
  have hE : Q b*E b h=X b*Ba b h+Bc b h :=
    actual_division b u hd hl hr he h
  have hV := Q_V b u hd hl hr he 0 h
  simp only [zero_smul,zero_sub,zero_add] at hV
  unfold rulingF scalarA receiverPart donorPart donorW
  rw [hZ, mul_assoc,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,hV,hE,
    Lrow_X b u.physical hd]
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,smul_smul,
    ← mul_assoc]
  module

private theorem commute_norm_mix (b : GraphBase K) (M : M2 (K:=K))
    (h : Fin 2) (A : M8 (K:=K))
    (h2 : Commute A (D b.physical 2*inv (D b.physical 1)))
    (h3 : Commute A (D b.physical 3*inv (D b.physical 1))) :
    Commute A (fullMix b M h*inv (D b.physical 1)) := by
  simp only [fullMix,Matrix.add_mul,Matrix.smul_mul]
  exact (commute_smul _ _ _ h2).add_right (commute_smul _ _ _ h3)

private theorem commute_norm_W (b : GraphBase K) (p x : K)
    (h : Fin 2) (A : M8 (K:=K))
    (hx : Commute A (X b))
    (h2 : Commute A (D b.physical 2*inv (D b.physical 1)))
    (h3 : Commute A (D b.physical 3*inv (D b.physical 1))) :
    Commute A (donorW b p x h*inv (D b.physical 1)) := by
  have ha : Commute A (Ba b h*inv (D b.physical 1)) :=
    commute_norm_mix b _ h A h2 h3
  have he : Commute A (E b h*inv (D b.physical 1)) :=
    commute_norm_mix b _ h A h2 h3
  have hv : Commute A (V b 0 h*inv (D b.physical 1)) := by
    simp only [V,zero_smul,zero_add,Matrix.add_mul,Matrix.sub_mul,
      Matrix.smul_mul,mul_assoc]
    exact (ha.add_right (commute_smul _ _ _ he)).sub_right (hx.mul_right he)
  simp only [donorW,Matrix.add_mul,Matrix.smul_mul]
  exact (commute_smul _ _ _ hv).add_right (commute_smul _ _ _ he)

/-- The actual donor contribution is a pair of commuting elements
of the normalized donor algebra, for every value of the ruling
coordinates. -/
theorem normalized_donorW_commute (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (p x : K) (h k : Fin 2) :
    Commute (donorW b p x h*inv (D b.physical 1))
      (donorW b p x k*inv (D b.physical 1)) := by
  let N := fun i : Fin 4 => D b.physical i*inv (D b.physical 1)
  have hX : N 0=X b := by simp [N,X,cache_eq]
  have hc (i j : Fin 4) : Commute (N i) (N j) :=
    DonorAlgebra.physical_commutes b.physical u hδ i j
  have hw (i : Fin 4) : Commute (N i) (donorW b p x h*inv (D b.physical 1)) := by
    apply commute_norm_W b p x h (N i)
    · rw [← hX]; exact hc i 0
    · exact hc i 2
    · exact hc i 3
  apply commute_norm_W b p x k
  · rw [← hX]; exact (hw 0).symm
  · exact (hw 2).symm
  · exact (hw 3).symm

def pfZ (b : GraphBase K) : K := pf (block (weightedZ b) 0)

/-- Pfaffian adjugate multiplication with the genuine weighted
alternating reference. The common scalar is the existing full-field
Pfaffian balance, not an independently selected block factor. -/
theorem padj_weightedZ (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) :
    padj (weightedZ b)*weightedZ b=pfZ b • (1 : M8) := by
  apply full_eq_of_blocks
  intro g k
  by_cases hg : g=k
  · subst k
    change block (padj (weightedZ b)*weightedZ b) g=
      block (pfZ b • (1 : M8)) g
    rw [block_mul _ _ (padj_even _),padj_block,block_smul,block_one]
    have hz := skew_of_transpose (block (weightedZ b) g)
      (Z_block_skew b u hd hc hr g)
    calc
      _ = PfaffianAdjugate.adj (entries (block (weightedZ b) g))*
          SkewProduct.skew (entries (block (weightedZ b) g)) :=
        congrArg (fun M : M4 => PfaffianAdjugate.adj
          (entries (block (weightedZ b) g))*M) hz
      _ = pf (block (weightedZ b) g) • (1 : M4) :=
        PfaffianAdjugate.right _
      _ = _ := by
        fin_cases g
        · rfl
        · rw [pfZ,pfZ_common b u hd hc hr]
  · rw [off_zero _ (even_mul (padj_even _) (Z_even b u hd)) _ _ hg,
      off_zero _ (even_smul _ even_one) _ _ hg]

/-- Exact removal of the donor-only quadratic matrix word from K3.
No receiver commutator is assumed. -/
theorem donorPart_cancels (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (p x : K) :
    donorPart b p x 0*padj (weightedZ b)*donorPart b p x 1=
      donorPart b p x 1*padj (weightedZ b)*donorPart b p x 0 := by
  let I := inv (D b.physical 1)
  let W := donorW b p x
  have hW : (W 0*I)*(W 1*I)=(W 1*I)*(W 0*I) :=
    (normalized_donorW_commute b u hδ p x 0 1).eq
  have hmid : W 0*I*W 1=W 1*I*W 0 := by
    have hh := congrArg (fun M : M8 => M*D b.physical 1) hW
    simpa only [mul_assoc,I,inv_left _ hd,mul_one] using hh
  have hp (i j : Fin 2) :
      donorPart b p x i*padj (weightedZ b)*donorPart b p x j=
        pfZ b • (weightedZ b*I*(W i*I*W j)) := by
    change (weightedZ b*I*W i)*padj (weightedZ b)*(weightedZ b*I*W j)=_
    calc
      _ = weightedZ b*I*W i*(padj (weightedZ b)*weightedZ b)*I*W j :=
        by noncomm_ring
      _ = _ := by
        rw [padj_weightedZ b u hd hc hr]
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
        congr 1
        noncomm_ring
  rw [hp 0 1,hp 1 0,hmid]

/-- The only surviving physical cubic term is linear in the
donor coefficients. The full donor-donor term is eliminated. -/
def mixedResidual (b : GraphBase K) (p x : K) : M8 :=
  let G := receiverPart b x
  let B := donorPart b p x
  let J := padj (weightedZ b)
  scalarA b p • (G 0*J*G 1-G 1*J*G 0)+
    (G 0*J*B 1+B 0*J*G 1-G 1*J*B 0-B 1*J*G 0)

theorem K3_mixed_only (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hd : (D b.physical 1).det≠0) (hl : (Lrow b 1).det≠0)
    (hr : b.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (p x : K) :
    K3 b p x=scalarA b p • mixedResidual b p x := by
  have hc := ActualRulingRatio.cgDen_ne b u
  have hB := donorPart_cancels b u.physical hδ hd hc hr p x
  unfold K3 mixedResidual
  rw [rulingF_split b u hd hl hr he p x 0,rulingF_split b u hd hl hr he p x 1]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_sub,smul_smul,hB]
  module

end
end Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
