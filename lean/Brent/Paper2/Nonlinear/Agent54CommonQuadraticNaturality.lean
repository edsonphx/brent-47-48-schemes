import Brent.Paper2.Nonlinear.Agent54CommonQuadraticDescent
import Brent.Paper2.Nonlinear.Agent33MarkedDescentPencils
import Brent.Paper2.Nonlinear.Agent31GraphRankPhysical

/-! The graph quadratic is proved over a selected algebraic root
component, whereas its fixed-source coefficients live over the
generic rational-function field. This module transports the actual
common polynomial, including its physical eta and boundary data.
It never specializes the independent seventh indeterminate. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating
open SpectralCofactorSource ActualDonorDivision
open DonorDivisionActualCoefficients
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
noncomputable section
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]
variable (f : F →+* G)

private theorem a54_blockAt_map (A : M8 (K:=F)) (g k : Fin 2) :
    (blockAt A g k).map f=blockAt (A.map f) g k := rfl

private theorem a54_pf_map (A : M4 (K:=F)) :
    f (pf A)=pf (A.map f) := by
  simp [pf,SkewProduct.pf,entries]

private theorem a54_padj_map (A : M4 (K:=F)) :
    (padj A).map f=padj (A.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj,entries,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew]

private theorem a54_adjCoeff_map (A B : M4 (K:=F)) (k : Fin 4) :
    (adjCoeff A B k).map f=adjCoeff (A.map f) (B.map f) k := by
  ext i j
  fin_cases k <;>
    simp [adjCoeff,minorCoeff,row,SmallDet.det3,Matrix.submatrix]

private theorem a54_boundaryRow_map (b : GraphBase F) (i : Fin 3) (j : Fin 4) :
    f (boundaryRow b (gauge b) i j)=
      boundaryRow (mapGraph f b) (gauge (mapGraph f b)) i j := by
  rw [boundaryRow_map,gauge_map]

private theorem a54_boundaryMatrix_map (b : GraphBase F) (i : Fin 3) :
    (boundaryMatrix b i).map f=boundaryMatrix (mapGraph f b) i := by
  simp [boundaryMatrix,a54_boundaryRow_map f]

private theorem a54_etaMatrix_map (b : GraphBase F) :
    (etaMatrix b).map f=etaMatrix (mapGraph f b) := by
  simp [etaMatrix,correction_map]

private theorem a54_fullMix_map (b : GraphBase F) (M : M2 (K:=F)) (h : Fin 2) :
    (fullMix b M h).map f=fullMix (mapGraph f b) (M.map f) h := by
  simp [fullMix]

private theorem a54_Ba_map (b : GraphBase F) (h : Fin 2) :
    (ActualDonorCancellation.Ba b h).map f=
      ActualDonorCancellation.Ba (mapGraph f b) h := by
  simp [ActualDonorCancellation.Ba,a54_fullMix_map f,a54_boundaryMatrix_map f]

private theorem a54_E_map (b : GraphBase F) (h : Fin 2) :
    (ActualDonorCancellation.E b h).map f=
      ActualDonorCancellation.E (mapGraph f b) h := by
  simp [ActualDonorCancellation.E,a54_fullMix_map f,a54_etaMatrix_map f]

private theorem a54_V_map (b : GraphBase F) (x : F) (h : Fin 2) :
    (ActualDonorCancellation.V b x h).map f=
      ActualDonorCancellation.V (mapGraph f b) (f x) h := by
  simp [ActualDonorCancellation.V,Matrix.map_mul,a54_Ba_map f,a54_E_map f]

private theorem a54_gauge_map (b : GraphBase F) :
    (fixedGauge b).map f=fixedGauge (mapGraph f b) := by
  simp [fixedGauge,Matrix.map_mul]

private theorem a54_fixedK_map (b : GraphBase F) :
    (fixedK b).map f=fixedK (mapGraph f b) := by
  simp [fixedK,Matrix.map_mul,a54_gauge_map f]

private theorem a54_fixedY_map (b : GraphBase F) (h : Fin 2) :
    (fixedY b h).map f=fixedY (mapGraph f b) h := by
  simp [fixedY,Matrix.map_mul]

private theorem a54_fixedV_map (b : GraphBase F) (x : F) (h : Fin 2) :
    (fixedV b x h).map f=fixedV (mapGraph f b) (f x) h := by
  simp [fixedV,Matrix.map_mul,a54_V_map f]

/-- Entrywise base change of every actual axis parameter. -/
def agent54_mapAxis (d : AxisData F) : AxisData G where
  A := d.A.map f
  Ar := d.Ar.map f
  O := d.O.map f
  Z := d.Z.map f
  Oi := d.Oi.map f
  Zi := d.Zi.map f
  Or := d.Or.map f
  Zr := d.Zr.map f
  Oir := d.Oir.map f
  Zir := d.Zir.map f
  Y := d.Y.map f
  V0 := d.V0.map f
  V1 := d.V1.map f
  rho := f d.rho
  ea := f d.ea
  ec := f d.ec

theorem agent54_actualAxisData_map (b : GraphBase F) (h g k : Fin 2) :
    agent54_mapAxis f (actualAxisData b h g k)=
      actualAxisData (mapGraph f b) h g k := by
  simp [agent54_mapAxis,actualAxisData,block_map,a54_blockAt_map f,
    a54_fixedK_map f,a54_fixedY_map f,a54_fixedV_map f,
    a54_E_map f,a54_pf_map f,Matrix.map_mul,
    ActualDonorCancellation.Ea,ActualDonorCancellation.Ec,a54_boundaryRow_map f]

private theorem a54_compound0_map (A W : M4 (K:=F)) :
    (compound0 A W).map f=compound0 (A.map f) (W.map f) := by
  simp [compound0,a54_padj_map f,Matrix.map_mul]

private theorem a54_compound1_map (A W : M4 (K:=F)) :
    (compound1 A W).map f=compound1 (A.map f) (W.map f) := by
  simp [compound1,a54_padj_map f,Matrix.map_mul]

private theorem a54_first_map (d : AxisData F) (A B Ar Br : M4 (K:=F)) :
    (first d A B Ar Br).map f=
      first (agent54_mapAxis f d) (A.map f) (B.map f) (Ar.map f) (Br.map f) := by
  simp [first,agent54_mapAxis,Matrix.map_mul]

private theorem a54_pair0_map (d : AxisData F) (V : M4 (K:=F)) :
    (pair0 d V).map f=pair0 (agent54_mapAxis f d) (V.map f) := by
  simp [pair0,agent54_mapAxis,a54_compound0_map f,Matrix.map_mul]

private theorem a54_pair1_map (d : AxisData F) (V : M4 (K:=F)) :
    (pair1 d V).map f=pair1 (agent54_mapAxis f d) (V.map f) := by
  simp [pair1,agent54_mapAxis,a54_compound1_map f,Matrix.map_mul]

private theorem a54_adjDiff_map (d : AxisData F) (B Br : M4 (K:=F)) :
    (adjDiff d B Br).map f=adjDiff (agent54_mapAxis f d) (B.map f) (Br.map f) := by
  simp [adjDiff,agent54_mapAxis,Matrix.map_mul]

private theorem a54_b00_map (d : AxisData F) :
    (b00 d).map f=b00 (agent54_mapAxis f d) := by
  simp [b00,a54_first_map f,a54_pair0_map f,agent54_mapAxis]

private theorem a54_b10_map (d : AxisData F) :
    (b10 d).map f=b10 (agent54_mapAxis f d) := by
  simp [b10,a54_first_map f,a54_pair1_map f,agent54_mapAxis]

private theorem a54_b01_map (d : AxisData F) :
    (b01 d).map f=b01 (agent54_mapAxis f d) := by
  simp [b01,a54_first_map f,a54_pair0_map f,agent54_mapAxis]

private theorem a54_b11_map (d : AxisData F) :
    (b11 d).map f=b11 (agent54_mapAxis f d) := by
  simp [b11,a54_first_map f,a54_pair1_map f,agent54_mapAxis]

private theorem a54_c0_map (d : AxisData F) :
    (c0 d).map f=c0 (agent54_mapAxis f d) := by
  simp [c0,a54_adjDiff_map f,a54_adjCoeff_map f,agent54_mapAxis]

private theorem a54_c1_map (d : AxisData F) :
    (c1 d).map f=c1 (agent54_mapAxis f d) := by
  simp [c1,a54_adjDiff_map f,a54_adjCoeff_map f,agent54_mapAxis]

private theorem a54_c2_map (d : AxisData F) :
    (c2 d).map f=c2 (agent54_mapAxis f d) := by
  simp [c2,a54_adjDiff_map f,a54_adjCoeff_map f,agent54_mapAxis]

private theorem a54_coeff0_map (d : AxisData F) (n : F) :
    (coeff0 d n).map f=coeff0 (agent54_mapAxis f d) (f n) := by
  simp [coeff0,a54_b00_map f,a54_b01_map f,a54_c0_map f,a54_c1_map f,
    a54_c2_map f,agent54_mapAxis]

private theorem a54_coeff1_map (d : AxisData F) (p n : F) :
    (coeff1 d p n).map f=coeff1 (agent54_mapAxis f d) (f p) (f n) := by
  simp [coeff1,a54_b00_map f,a54_b10_map f,a54_b01_map f,a54_b11_map f,
    a54_c0_map f,a54_c1_map f,a54_c2_map f,agent54_mapAxis]

private theorem a54_coeff2_map (d : AxisData F) (p : F) :
    (coeff2 d p).map f=coeff2 (agent54_mapAxis f d) (f p) := by
  simp [coeff2,a54_b10_map f,a54_b11_map f,
    a54_c0_map f,a54_c1_map f,a54_c2_map f,agent54_mapAxis]

theorem agent54_commonPoly_map (d : AxisData F) (p n : F) (i j : Fin 4) :
    (commonPoly d p n i j).map f=
      commonPoly (agent54_mapAxis f d) (f p) (f n) i j := by
  have h0 := congrArg (fun M : M4 (K:=G) => M i j) (a54_coeff0_map f d n)
  have h1 := congrArg (fun M : M4 (K:=G) => M i j) (a54_coeff1_map f d p n)
  have h2 := congrArg (fun M : M4 (K:=G) => M i j) (a54_coeff2_map f d p)
  change f (coeff0 d n i j)=_ at h0
  change f (coeff1 d p n i j)=_ at h1
  change f (coeff2 d p i j)=_ at h2
  simp [commonPoly,h0,h1,h2]

/-- Naturality for the actual physical polynomial, not an independently
chosen polynomial over the extension field. -/
theorem agent54_actualCommonPoly_map (b : GraphBase F) (h g k : Fin 2) (i j : Fin 4) :
    (actualCommonPoly b h g k i j).map f=
      actualCommonPoly (mapGraph f b) h g k i j := by
  unfold actualCommonPoly
  rw [agent54_commonPoly_map f,agent54_actualAxisData_map f,ratio_map f]
  simp [ratio_map f,mapGraph]

/-- No algebraic root component can kill a nonzero fixed-source
coefficient: coefficientwise injectivity of the actual base embedding. -/
theorem agent54_actualCommonPoly_descend (b : GraphBase F) (h g k : Fin 2)
    (hz : actualCommonPoly (mapGraph f b) h g k=0) :
    actualCommonPoly b h g k=0 := by
  ext i j
  have he := agent54_actualCommonPoly_map f b h g k i j
  rw [hz] at he
  have hzero : (actualCommonPoly b h g k i j).map f=0 := he
  change actualCommonPoly b h g k i j=0
  apply Polynomial.ext
  intro n
  apply f.injective
  have hc := congrArg (fun P : Polynomial G => P.coeff n) hzero
  simpa [Polynomial.coeff_map] using hc

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
