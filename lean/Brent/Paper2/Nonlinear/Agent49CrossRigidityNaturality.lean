import Brent.Paper2.Nonlinear.Agent49CrossRigidityQuadratic
import Brent.Paper2.Nonlinear.Agent33MarkedDescentPencils
import Brent.Paper2.Nonlinear.Agent31GraphRankPhysical

/-! The actual C195-G numerator is natural in the six fixed source
coordinates. All checked matrix inverses, archived eta polynomials,
boundary mixing coefficients and complementary compounds are mapped,
not specialized at a numerical root. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent49CrossRigidity
open PhysicalSource CubicBalance SourceAlternating SpectralCofactorSource
open Agent35CrossComplement ActualDonorCancellation
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
open PhysicalReference (rulingRatio)
noncomputable section
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]
variable (e : F →+* G)

@[simp] theorem blockAt_map (A : M8 (K:=F)) (g k : Fin 2) :
    (blockAt A g k).map e=blockAt (A.map e) g k := rfl

@[simp] theorem pf_map (A : M4 (K:=F)) :
    e (pf A)=pf (A.map e) := by
  simp [pf,entries,SkewProduct.pf]

@[simp] theorem padj_map (A : M4 (K:=F)) :
    (padj A).map e=padj (A.map e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj,entries,PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew]

@[simp] theorem adjCoeff_map (A B : M4 (K:=F)) (k : Fin 4) :
    (adjCoeff A B k).map e=adjCoeff (A.map e) (B.map e) k := by
  ext i j
  fin_cases k <;> simp [adjCoeff,minorCoeff,SpectralCofactorSource.row,
    SmallDet.det3,Matrix.submatrix_apply,apply_ite]

@[simp] theorem boundaryEntry_map (b : GraphBase F) (i : Fin 3) (j : Fin 4) :
    e (boundaryRow b (gauge b) i j)=
      boundaryRow (mapGraph e b) (gauge (mapGraph e b)) i j := by
  rw [boundaryRow_map,gauge_map]

@[simp] theorem boundaryMatrix_map (b : GraphBase F) (k : Fin 3) :
    (DonorDivisionActualCoefficients.boundaryMatrix b k).map e=
      DonorDivisionActualCoefficients.boundaryMatrix (mapGraph e b) k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DonorDivisionActualCoefficients.boundaryMatrix]

@[simp] theorem etaMatrix_map (b : GraphBase F) :
    (DonorDivisionActualCoefficients.etaMatrix b).map e=
      DonorDivisionActualCoefficients.etaMatrix (mapGraph e b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DonorDivisionActualCoefficients.etaMatrix,correction_map]

@[simp] theorem fullMix_map (b : GraphBase F) (M : M2 (K:=F)) (h : Fin 2) :
    (ActualDonorDivision.fullMix b M h).map e=
      ActualDonorDivision.fullMix (mapGraph e b) (M.map e) h := by
  simp [ActualDonorDivision.fullMix]

@[simp] theorem Ba_map (b : GraphBase F) (h : Fin 2) :
    (Ba b h).map e=Ba (mapGraph e b) h := by
  simp [Ba]

@[simp] theorem E_map (b : GraphBase F) (h : Fin 2) :
    (ActualDonorCancellation.E b h).map e=
      ActualDonorCancellation.E (mapGraph e b) h := by
  simp [ActualDonorCancellation.E]

@[simp] theorem V_map (b : GraphBase F) (x : F) (h : Fin 2) :
    (ActualDonorCancellation.V b x h).map e=
      ActualDonorCancellation.V (mapGraph e b) (e x) h := by
  simp [ActualDonorCancellation.V,Matrix.map_mul]

@[simp] theorem fixedGauge_map (b : GraphBase F) :
    (fixedGauge b).map e=fixedGauge (mapGraph e b) := by
  simp [fixedGauge,Matrix.map_mul]

@[simp] theorem fixedK_map (b : GraphBase F) :
    (fixedK b).map e=fixedK (mapGraph e b) := by
  simp [fixedK,Matrix.map_mul]

@[simp] theorem fixedY_map (b : GraphBase F) (h : Fin 2) :
    (fixedY b h).map e=fixedY (mapGraph e b) h := by
  simp [fixedY,Matrix.map_mul]

@[simp] theorem fixedV_map (b : GraphBase F) (x : F) (h : Fin 2) :
    (fixedV b x h).map e=fixedV (mapGraph e b) (e x) h := by
  simp [fixedV,Matrix.map_mul]

def mapAxisData (d : AxisData F) : AxisData G where
  A := d.A.map e
  Ar := d.Ar.map e
  O := d.O.map e
  Z := d.Z.map e
  Oi := d.Oi.map e
  Zi := d.Zi.map e
  Or := d.Or.map e
  Zr := d.Zr.map e
  Oir := d.Oir.map e
  Zir := d.Zir.map e
  Y := d.Y.map e
  V0 := d.V0.map e
  V1 := d.V1.map e
  rho := e d.rho
  ea := e d.ea
  ec := e d.ec

theorem axisData_map (b : GraphBase F) (h g k : Fin 2) :
    mapAxisData e (actualAxisData b h g k)=
      actualAxisData (mapGraph e b) h g k := by
  simp [mapAxisData,actualAxisData,block_map,Matrix.map_mul,Ea,Ec]

@[simp] theorem first_map (d : AxisData F) (A B Ar Br : M4 (K:=F)) :
    (first d A B Ar Br).map e=
      first (mapAxisData e d) (A.map e) (B.map e) (Ar.map e) (Br.map e) := by
  simp [first,mapAxisData,Matrix.map_mul]

@[simp] theorem pair0_map (d : AxisData F) (V : M4 (K:=F)) :
    (pair0 d V).map e=pair0 (mapAxisData e d) (V.map e) := by
  simp [pair0,compound0,mapAxisData,Matrix.map_mul]

@[simp] theorem pair1_map (d : AxisData F) (V : M4 (K:=F)) :
    (pair1 d V).map e=pair1 (mapAxisData e d) (V.map e) := by
  simp [pair1,compound1,mapAxisData,Matrix.map_mul]

@[simp] theorem adjDiff_map (d : AxisData F) (B Br : M4 (K:=F)) :
    (adjDiff d B Br).map e=
      adjDiff (mapAxisData e d) (B.map e) (Br.map e) := by
  simp [adjDiff,mapAxisData,Matrix.map_mul]

@[simp] theorem coeff0_map (d : AxisData F) (n : F) :
    (coeff0 d n).map e=coeff0 (mapAxisData e d) (e n) := by
  simp [coeff0,b00,b01,c0,c1,c2,mapAxisData,Matrix.map_one]

@[simp] theorem coeff1_map (d : AxisData F) (p n : F) :
    (coeff1 d p n).map e=coeff1 (mapAxisData e d) (e p) (e n) := by
  simp [coeff1,b00,b10,b01,b11,c0,c1,c2,mapAxisData,Matrix.map_one]

@[simp] theorem coeff2_map (d : AxisData F) (p : F) :
    (coeff2 d p).map e=coeff2 (mapAxisData e d) (e p) := by
  simp [coeff2,b10,b11,c0,c1,c2,mapAxisData,Matrix.map_one]

/-- The coefficient itself belongs to the fixed source field. -/
theorem leading_map (b : GraphBase F) (h g k : Fin 2) :
    (leading b h g k).map e=leading (mapGraph e b) h g k := by
  rw [leading,coeff2_map,axisData_map,ratio_map]
  rfl

theorem commonPoly_map (d : AxisData F) (p n : F) (i j : Fin 4) :
    Polynomial.map e (commonPoly d p n i j)=
      commonPoly (mapAxisData e d) (e p) (e n) i j := by
  have h0 := congrFun (congrFun (coeff0_map e d n) i) j
  have h1 := congrFun (congrFun (coeff1_map e d p n) i) j
  have h2 := congrFun (congrFun (coeff2_map e d p) i) j
  simp only [Matrix.map_apply] at h0 h1 h2
  simp [commonPoly,h0,h1,h2]

theorem actualCommonPoly_map (b : GraphBase F) (h g k : Fin 2) (i j : Fin 4) :
    Polynomial.map e (actualCommonPoly b h g k i j)=
      actualCommonPoly (mapGraph e b) h g k i j := by
  simp only [actualCommonPoly,commonPoly_map,axisData_map,ratio_map,map_neg,map_add,
    map_mul,cg_map,physical_map]
  rfl

theorem actualCommonPoly_descend (b : GraphBase F) (h g k : Fin 2)
    (hz : actualCommonPoly (mapGraph e b) h g k=0) :
    actualCommonPoly b h g k=0 := by
  ext i j n
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Polynomial G) =>
    (M i j).coeff n) hz
  rw [← actualCommonPoly_map e b h g k i j,Polynomial.coeff_map] at he
  apply e.injective
  simpa using he

end
end Brent.Paper2.Nonlinear.Receiving.Agent49CrossRigidity
