import Brent.Paper2.Nonlinear.TangentSourceResiduals
import Brent.Paper2.Nonlinear.CrossRigidityNaturality

/-! The two tangent residuals belong to the unchanged fixed source
field. Every source matrix, archived correction and checked inverse is
transported by the same field homomorphism. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentSourceNaturality

open PhysicalSource CubicBalance SourceAlternating ActualDonorDivision
open ActualDonorCancellation ActualAffineInverse ActualOddRulingDegree
open TangentPolynomialCertificate TangentPolarReduction TangentSourceResiduals
open TangentBezoutCertificate LeftScalar3
open MarkedDescentNaturality MarkedDescentPencils
open PhysicalReference (weightedZ rulingRatio)
noncomputable section
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]
variable (e : F →+* G)

@[simp] theorem padj_full_map (A : M8 (K:=F)) :
    (ActualOddRulingDegree.padj A).map e=
      ActualOddRulingDegree.padj (A.map e) := by
  ext i j
  by_cases h : i.val/4=j.val/4
  · simp only [Matrix.map_apply,ActualOddRulingDegree.padj,h,if_true]
    have he := congrArg (fun M : M4 (K:=G) =>
      M (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
      (CrossRigidity.padj_map e (block A (Fin.ofNat 2 (i.val/4))))
    simpa only [SpectralCofactorSource.padj,Matrix.map_apply,
      MarkedDescentNaturality.block_map] using he
  · simp only [Matrix.map_apply,ActualOddRulingDegree.padj,h,if_false,map_zero]

@[simp] theorem Lrow_map (b : GraphBase F) (h : Fin 4) :
    (Lrow b h).map e=Lrow (mapGraph e b) h := by
  simp only [Lrow,Matrix.map_mul,transpose_map,R_map,Om_map,physical_map]

@[simp] theorem Bc_map (b : GraphBase F) (h : Fin 2) :
    (Bc b h).map e=Bc (mapGraph e b) h := by
  simp only [Bc,CrossRigidity.fullMix_map,CrossRigidity.boundaryMatrix_map]

@[simp] theorem receiverPart_map (b : GraphBase F) (h : Fin 2) :
    (receiverPart (EtaArchive.actualSource b) h).map e=
      receiverPart (EtaArchive.actualSource (mapGraph e b)) h := by
  change (R b.physical (ActualNumerators.oddIndex h)).map e=
    R (mapGraph e b).physical (ActualNumerators.oddIndex h)
  rw [R_map,physical_map]

@[simp] theorem donorCoefficient_map (b : GraphBase F) (y : F) (h : Fin 2) :
    (donorCoefficient b y h).map e=donorCoefficient (mapGraph e b) (e y) h := by
  simp only [donorCoefficient,add_map,sub_map,Matrix.map_mul,smul_map,
    Lrow_map,CrossRigidity.Ba_map,Bc_map,map_add,cg_map,physical_map]

@[simp] theorem polarCoefficient_map (b : GraphBase F) (y : F)
    (A : Fin 2 → M8 (K:=F)) (U Z : M8 (K:=F)) :
    (polarCoefficient b y A U Z).map e=
      polarCoefficient (mapGraph e b) (e y) (fun h => (A h).map e)
        (U.map e) (Z.map e) := by
  simp only [polarCoefficient,add_map,sub_map,Matrix.map_mul,
    donorCoefficient_map,CrossRigidity.fixedV_map,padj_full_map,Om_map,physical_map]

@[simp] theorem gramTerm_map (b : GraphBase F) (i : Fin 3) :
    (gramTerm b i).map e=gramTerm (mapGraph e b) i := by
  fin_cases i <;>
    simp only [gramTerm,Matrix.cons_val_zero,Matrix.cons_val_succ,
      gramZero,gramLinear,gramQuadratic,add_map,Matrix.map_mul,
      Lrow_map,R_map,physical_map]

@[simp] theorem weightedTerm_map (b : GraphBase F) (i : Fin 3) :
    (weightedTerm b i).map e=weightedTerm (mapGraph e b) i := by
  fin_cases i <;>
    simp only [weightedTerm,Matrix.cons_val_zero,Matrix.cons_val_succ,
      add_map,Matrix.map_mul,transpose_map,padj_full_map,
      weightedZ_map,R_map,physical_map]

@[simp] theorem polarTerm_map (b : GraphBase F) (y : F) (i : Fin 3) :
    e (polarTerm b y i)=polarTerm (mapGraph e b) (e y) i := by
  have h := congrArg (fun M : M8 (K:=G) => M 0 0)
    (polarCoefficient_map e b y (receiverPart (EtaArchive.actualSource b))
      (padj (gramTerm b i)) (padj (weightedTerm b i)))
  have hA : (fun h => (receiverPart (EtaArchive.actualSource b) h).map e)=
      receiverPart (EtaArchive.actualSource (mapGraph e b)) :=
    funext (receiverPart_map e b)
  simpa only [Matrix.map_apply,polarTerm,hA,padj_full_map,
    gramTerm_map,weightedTerm_map] using h

@[simp] theorem coefficients_map (b : GraphBase F) (h : Fin 2) (i : Fin 3) :
    e (coefficients b h i)=coefficients (mapGraph e b) h i := by
  by_cases hh : h=0 <;>
    simp only [coefficients,hh,if_true,if_false,map_sub,
      polarTerm_map,map_zero,map_one]

@[simp] theorem bracketTerm_map (b : GraphBase F) (h : Fin 4) :
    e (bracketTerm b h)=bracketTerm (mapGraph e b) h := by
  have hm : (bracket (padj (weightedZ b)*Lrow b h)
      (receiverPart (EtaArchive.actualSource b) 0)
      (receiverPart (EtaArchive.actualSource b) 1)).map e=
    bracket (padj (weightedZ (mapGraph e b))*Lrow (mapGraph e b) h)
      (receiverPart (EtaArchive.actualSource (mapGraph e b)) 0)
      (receiverPart (EtaArchive.actualSource (mapGraph e b)) 1) := by
    simp only [bracket,sub_map,Matrix.map_mul,receiverPart_map,
      padj_full_map,weightedZ_map,Lrow_map]
  exact congrArg (fun M : M8 (K:=G) => M 0 0) hm

@[simp] theorem constantResidual_map (b : GraphBase F) :
    e (constantResidual b)=constantResidual (mapGraph e b) := by
  simp only [constantResidual,QuadraticTangentReduction.constantResidual,
    smul_eq_mul,map_add,map_sub,map_mul,map_neg,coefficients_map,
    bracketTerm_map,ratio_map,cg_map,physical_map]

@[simp] theorem linearResidual_map (b : GraphBase F) :
    e (linearResidual b)=linearResidual (mapGraph e b) := by
  simp only [linearResidual,QuadraticTangentReduction.linearResidual,
    smul_eq_mul,map_add,map_sub,map_mul,map_neg,coefficients_map,
    bracketTerm_map,ratio_map,cg_map,physical_map]

theorem residuals_descend (b : GraphBase F)
    (hc : constantResidual (mapGraph e b)=0)
    (hl : linearResidual (mapGraph e b)=0) :
    constantResidual b=0 ∧ linearResidual b=0 := by
  constructor
  · apply e.injective
    simpa only [constantResidual_map,map_zero] using hc
  · apply e.injective
    simpa only [linearResidual_map,map_zero] using hl

end
end Brent.Paper2.Nonlinear.Receiving.TangentSourceNaturality
