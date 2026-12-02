import Brent.Paper2.Nonlinear.Agent57GraphAxisBoundary
import Brent.Paper2.Nonlinear.Agent52GraphPivot
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsGraphPivot
import Brent.Paper2.Nonlinear.Agent33MarkedDescentPencils

/-! Fixed-source units descend into the actual two graph components.
The root-specific determinants use their own modular certificates;
there is no specialization of a fraction-field identity in the moving root. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent57GraphAxis
open PhysicalSource ActualCrossReduction ActualDonorCancellation
open GraphReflection
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
open PhysicalReference (refR rulingRatio)
noncomputable section

section Transport
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
    [DecidableEq F] [DecidableEq G]
variable (f : F →+* G)

theorem mapped_ne (x : F) (hx : x≠0) : f x≠0 := by
  intro hz
  apply hx
  apply f.injective
  simpa only [map_zero] using hz

theorem mapped_det_ne {n : Nat} (M : Matrix (Fin n) (Fin n) F)
    (h : M.det≠0) : (M.map f).det≠0 := by
  rw [← determinant_map]
  exact mapped_ne f _ h

theorem physical_open_map (b : PhysicalSource.Base F) (u : UnitOpen b) :
    UnitOpen (mapPhysical f b) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact mapped_ne f _ u.A
  · exact mapped_ne f _ u.T
  · simpa [mapPhysical] using mapped_ne f _ u.A1
  · simpa [mapPhysical] using mapped_ne f _ u.k
  · simpa [mapPhysical] using mapped_ne f _ u.sr
  · simpa [mapPhysical] using mapped_ne f _ u.sr1
  · exact mapped_ne f _ u.z
  · simpa [mapPhysical] using mapped_ne f _ u.z1
  · simpa [mapPhysical] using mapped_ne f _ u.z2
  · exact mapped_ne f _ u.w
  · simpa [mapPhysical] using mapped_ne f _ u.wz
  · simpa [PhysicalSource.G,PhysicalSource.G0,PhysicalSource.k,mapPhysical] using
      mapped_ne f _ u.G

theorem graphY_map (b : GraphBase F) :
    (graphY b.A b.T b.z b.y b.c).map f=
      graphY (mapGraph f b).A (mapGraph f b).T (mapGraph f b).z
        (mapGraph f b).y (mapGraph f b).c := by
  simp only [graphY,Matrix.map_add,smul_map,rawP_map,rawQ_map,cgraph_map]
  rfl

theorem reflected_had_map (b : PhysicalSource.Base F) (M : M2 (K:=F)) :
    (GraphReflection.had b M).map f=
      GraphReflection.had (mapPhysical f b) (M.map f) := by
  unfold GraphReflection.had
  rw [hadamard_map,had_map]
  rfl

theorem BN_map (b : PhysicalSource.Base F) :
    (BN b).map f=BN (mapPhysical f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BN,PhysicalSource.L,mapPhysical,Matrix.map_apply]

theorem reflection_map (b : PhysicalSource.Base F) :
    f (GraphReflection.F b)=GraphReflection.F (mapPhysical f b) := by
  simp [GraphReflection.F,hn,dn,BN_map,mapPhysical]

theorem odd_scalar_map (b : PhysicalSource.Base F) :
    f (lvN b)=lvN (mapPhysical f b) := by
  simp only [lvN,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,
    reflection_map,hn,dn,tr_map,det_map,BN_map]
  rfl

theorem graph_open_map (b : GraphBase F) (u : GraphOpen b) :
    GraphOpen (mapGraph f b) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← physical_map]
    exact physical_open_map f _ u.physical
  · simpa [mapGraph] using mapped_ne f _ u.plus
  · simpa [mapGraph] using mapped_ne f _ u.minus
  · simpa [mapGraph] using mapped_ne f _ u.Tp
  · simpa [mapGraph,ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil] using
      mapped_ne f _ u.g1
  · rw [← graphY_map]
    exact mapped_det_ne f _ u.evenGraph
  · rw [← graphY_map,← physical_map,← reflected_had_map]
    exact mapped_det_ne f _ u.oddGraph
  · rw [← physical_map,← reflection_map]
    exact mapped_ne f _ u.refl
  · rw [← physical_map,← odd_scalar_map]
    exact mapped_ne f _ u.oddScalar
  · have h := mapped_det_ne f _ u.evenFrame
    rw [Matrix.map_mul] at h
    have hg := gauge_map f b
    have hv := congrArg Gauge.V hg
    have hj := congrArg Gauge.J hg
    change (gauge b).V.map f=(gauge (mapGraph f b)).V at hv
    change (gauge b).J.map f=(gauge (mapGraph f b)).J at hj
    rwa [hv,hj] at h
  · have h := mapped_det_ne f _ u.oddFrame
    rw [Matrix.map_mul] at h
    have hg := gauge_map f b
    have hv := congrArg Gauge.Vo hg
    have hj := congrArg Gauge.J hg
    change (gauge b).Vo.map f=(gauge (mapGraph f b)).Vo at hv
    change (gauge b).J.map f=(gauge (mapGraph f b)).J at hj
    rwa [hv,hj] at h

theorem rulingMatrix_map (b : GraphBase F) :
    (ActualRulingRatio.rulingMatrix b).map f=
      ActualRulingRatio.rulingMatrix (mapGraph f b) := by
  have hg := congrArg Gauge.tg (gauge_map f b)
  change (gauge b).tg.map f=(gauge (mapGraph f b)).tg at hg
  have he (i j : Fin 2) : f ((gauge b).tg i j)=
      (gauge (mapGraph f b)).tg i j := congrFun (congrFun hg i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ActualRulingRatio.rulingMatrix,he,cg_map,mapGraph,Matrix.map_apply] <;>
    rw [← physical_map] <;> rfl

theorem Ec_map (b : GraphBase F) : f (Ec b)=Ec (mapGraph f b) := by
  unfold Ec
  rw [boundaryRow_map,gauge_map]

theorem fixedPencil_map (b : GraphBase F) :
    (ActualMixedCubic.fixedPencil b (rulingRatio b)).map f=
      ActualMixedCubic.fixedPencil (mapGraph f b) (rulingRatio (mapGraph f b)) := by
  simp [ActualMixedCubic.fixedPencil,Matrix.map_sub,ratio_map]

theorem intertwiner_block_map (b : GraphBase F) :
    (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).map f=
      CubicBalance.blockAt (CubicBalance.intertwiner (mapGraph f b)) 0 1 := by
  have h : (CubicBalance.intertwiner b).map f=
      CubicBalance.intertwiner (mapGraph f b) := by
    simp [CubicBalance.intertwiner,Matrix.map_mul]
  change CubicBalance.blockAt ((CubicBalance.intertwiner b).map f) 0 1=_
  rw [h]
end Transport

section Graph
open Agent27RankSource (K base)
open Agent27RankGraph (baseFieldMap graphRoot graphOther graph_sum graph_product)
open Agent31GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (Agent31GraphRankLocal.L o) := Classical.decEq _

theorem physical_graph_open :
    GraphOpen (physicalBase o) :=
  graph_open_map (baseFieldMap o) base (Agent34PhysicalUnits.graph_open o)

theorem physical_graph_donor :
    (D (physicalBase o).physical 1).det≠0 := by
  change (D (mapGraph (baseFieldMap o) base).physical 1).det≠0
  rw [← physical_map,← D_map]
  exact mapped_det_ne (baseFieldMap o) _ (Agent34PhysicalUnits.donor_reference o)

theorem physical_graph_receiver :
    (R (physicalBase o).physical 1).det≠0 := by
  change (R (mapGraph (baseFieldMap o) base).physical 1).det≠0
  rw [← physical_map,← R_map]
  exact mapped_det_ne (baseFieldMap o) _ (Agent34PhysicalUnits.receiver_reference o)

theorem physical_graph_omega :
    (Om (physicalBase o).physical).det≠0 := by
  rw [← Agent31GraphRankPhysical.sourceOm_binding]
  exact Agent34PhysicalUnitsGraphPivot.graph_omega_ne o

theorem physical_graph_Q :
    (Q (physicalBase o)).det≠0 := by
  change (Q (mapGraph (baseFieldMap o) base)).det≠0
  rw [← Q_map]
  exact mapped_det_ne (baseFieldMap o) _ (Agent34PhysicalUnits.Q_nonzero o)

theorem physical_graph_sum :
    graphRoot o+graphOther o= -cg (physicalBase o).physical := by
  rw [← graphCg_binding o]
  exact graph_sum o

theorem physical_graph_prod :
    graphRoot o*graphOther o= -(physicalBase o).A := by
  change _= -(physicalBase o).physical.A
  rw [← graphA_binding o]
  exact graph_product o

/-- All nineteen chart fields, with independently transferred fixed
units and the reference determinants in the actual graph fields. -/
theorem physical_graph_chart (a d : Agent31GraphRankLocal.L o) :
    OpenChart (physicalBase o) ⟨0,a,d⟩ (graphRoot o) (graphOther o) := by
  let b := physicalBase o
  let f := baseFieldMap o
  let l := graphRoot o
  let m := graphOther o
  have hu := physical_graph_open o
  have hD := physical_graph_donor o
  have hQ := physical_graph_Q o
  have hO := physical_graph_omega o
  have hL := Agent52GraphPivot.graph_ref_left_nonzero o
  have hM := Agent52GraphPivot.graph_ref_right_nonzero o
  have hs := physical_graph_sum o
  have hp := physical_graph_prod o
  have hSl : (shift (X b) l).det≠0 := by
    have h := congrArg Matrix.det (PhysicalReference.reference_linear b hu.physical hD l)
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_mul] at h
    intro hz
    rw [hz,mul_zero] at h
    exact (mul_ne_zero hL hO) h
  have hSm : (shift (X b) m).det≠0 := by
    have h := congrArg Matrix.det (PhysicalReference.reference_linear b hu.physical hD m)
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_mul] at h
    intro hz
    rw [hz,mul_zero] at h
    exact (mul_ne_zero hM hO) h
  refine ⟨hu,ActualDonorUnits.delta_of_reference _ hu.physical hD,?_,
    hQ,?_,?_,?_,?_,?_,?_,Agent31GraphRankLocal.distinct o,?_,?_,
    hSl,hSm,hL,hM,?_,?_⟩
  · change (CubicBalance.blockAt (CubicBalance.intertwiner (mapGraph f base)) 0 1).det≠0
    rw [← intertwiner_block_map]
    exact mapped_det_ne f _ (Agent34PhysicalUnits.intertwiner_nonzero o)
  · change (ActualRulingRatio.rulingMatrix (mapGraph f base)).det≠0
    rw [← rulingMatrix_map]
    exact mapped_det_ne f _ (Agent34PhysicalUnits.ruling_matrix_nonzero o)
  · change ruling (mapGraph f base) (gauge (mapGraph f base)) 0≠0
    rw [← actual_ruling_map]
    exact mapped_ne f _ (Agent34PhysicalUnits.ruling_zero_nonzero o)
  · change Ec (mapGraph f base)≠0
    rw [← Ec_map]
    exact mapped_ne f _ (Agent34PhysicalUnits.Ec_nonzero o)
  · exact mapped_ne f _ (Agent34PhysicalUnits.r_nonzero o)
  · change (ActualMixedCubic.fixedPencil (mapGraph f base)
      (rulingRatio (mapGraph f base))).det≠0
    rw [← fixedPencil_map]
    exact mapped_det_ne f _ (Agent34PhysicalUnits.fixed_pencil_nonzero o)
  · change rulingRatio (mapGraph f base)*cg (mapGraph f base).physical+
      (mapGraph f base).A*(rulingRatio (mapGraph f base))^2-1≠0
    rw [← ratio_map,← physical_map,← cg_map]
    simpa [mapGraph] using mapped_ne f _ (Agent34PhysicalUnits.mobius_nonzero o)
  · simpa only [Input.u,zero_mul,sub_zero] using hs
  · simpa only [Input.u,zero_mul,zero_sub] using hp
  · unfold ActualAffineInverse.Lfull
    rw [cache_eq,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hL hO
  · unfold ActualAffineInverse.Lfull
    rw [cache_eq,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hM hO

end Graph
end
end Brent.Paper2.Nonlinear.Receiving.Agent57GraphAxis
