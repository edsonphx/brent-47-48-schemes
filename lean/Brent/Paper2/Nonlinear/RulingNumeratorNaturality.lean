import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.MarkedDescentPencils

/-! Naturality of the original ruling numerators under field embeddings.
These identities depend only on the source formulas and the receiving
pencils. Keeping them separate lets the quadratic descent be checked
before the actual cubic obstruction is closed. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicObstruction
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualNumerators SourceAlternating
open MarkedDescentNaturality MarkedDescentPencils
open PhysicalReference (weightedZ rulingRatio)
noncomputable section

variable {F G : Type*} [Field F] [CharZero F] [DecidableEq F]
  [Field G] [CharZero G] [DecidableEq G] (f : F →+* G)

@[simp] theorem endpoint_row_map (b : GraphBase F) (i : Fin 3) (j : Fin 4) :
    f (boundaryRow b (gauge b) i j)=
      boundaryRow (mapGraph f b) (gauge (mapGraph f b)) i j := by
  rw [boundaryRow_map f, gauge_map f]

@[simp] theorem endpoint_Ec_map (b : GraphBase F) :
    f (Ec b)=Ec (mapGraph f b) := endpoint_row_map f b 2 0

@[simp] theorem endpoint_boundaryMatrix_map (b : GraphBase F) (i : Fin 3) :
    (DonorDivisionActualCoefficients.boundaryMatrix b i).map f=
      DonorDivisionActualCoefficients.boundaryMatrix (mapGraph f b) i := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [DonorDivisionActualCoefficients.boundaryMatrix]

@[simp] theorem endpoint_fullMix_map (b : GraphBase F) (C : M2 (K:=F)) (h : Fin 2) :
    (fullMix b C h).map f=fullMix (mapGraph f b) (C.map f) h := by
  simp [fullMix,Matrix.map_add]

@[simp] theorem endpoint_Ba_map (b : GraphBase F) (h : Fin 2) :
    (Ba b h).map f=Ba (mapGraph f b) h := by simp [Ba]

@[simp] theorem endpoint_Bc_map (b : GraphBase F) (h : Fin 2) :
    (Bc b h).map f=Bc (mapGraph f b) h := by simp [Bc]

@[simp] theorem endpoint_Lrow_map (b : GraphBase F) (i : Fin 4) :
    (Lrow b i).map f=Lrow (mapGraph f b) i := by
  simp [Lrow,Matrix.map_mul]

@[simp] theorem endpoint_weightedZ_map (b : GraphBase F) :
    (weightedZ b).map f=weightedZ (mapGraph f b) := by
  simp [weightedZ,Matrix.map_mul]

@[simp] theorem endpoint_padj_map (M : M8 (K:=F)) :
    (padj M).map f=padj (M.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj,entries,block,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,Fin.ofNat]

@[simp] theorem endpoint_rulingD_map (p x : F) :
    f (rulingD p x)=rulingD (f p) (f x) := by simp [rulingD]

@[simp] theorem endpoint_rulingN_map (b : GraphBase F) (p x : F) :
    f (rulingN b p x)=rulingN (mapGraph f b) (f p) (f x) := by
  simp [rulingN,mapGraph]

@[simp] theorem endpoint_rulingF_map (b : GraphBase F) (p x : F) (h : Fin 2) :
    (rulingF b p x h).map f=rulingF (mapGraph f b) (f p) (f x) h := by
  simp only [rulingF,Matrix.map_add,Matrix.map_sub,Matrix.map_mul,smul_map,
    map_mul,map_sub,map_one,map_pow,map_add,cg_map,physical_map,
    endpoint_Ec_map,endpoint_Lrow_map,R_map,endpoint_rulingN_map,
    endpoint_rulingD_map,endpoint_Ba_map,endpoint_Bc_map]
  rfl

end
end Brent.Paper2.Nonlinear.Receiving.CubicObstruction
