import Brent.Paper2.Nonlinear.Agent93CubicObstructionEndpointUnits
import Brent.Paper2.Nonlinear.Agent73CubicRulingClosureRemainder
import Brent.Paper2.Nonlinear.Agent33MarkedDescentPencils

/-! The actual cubic ruling obstruction is zero. Both graph roots
are evaluated in a characteristic-zero field extension of the
independent generic source. The modular residue is used ONLY for
endpoint units, and the obstruction descends by field injectivity. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualNumerators SourceAlternating
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
open PhysicalReference (weightedZ rulingRatio)
noncomputable section

section Naturality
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

@[simp] theorem endpoint_obstruction_map (b : GraphBase F) (p : F) :
    (Agent73CubicRulingClosure.obstruction b p).map f=
      Agent73CubicRulingClosure.obstruction (mapGraph f b) (f p) := by
  simp only [Agent73CubicRulingClosure.obstruction,Agent73CubicRulingClosure.rem0,
    Agent73CubicRulingClosure.rem1,Agent73CubicRulingClosure.k0,
    Agent73CubicRulingClosure.k1,Agent73CubicRulingClosure.k2,
    Agent73CubicRulingClosure.f0,Agent73CubicRulingClosure.f1,
    Agent73CubicRulingClosure.Z,Matrix.map_add,Matrix.map_sub,Matrix.map_mul,
    smul_map,endpoint_rulingF_map,map_zero,map_one,endpoint_padj_map,
    endpoint_weightedZ_map,cg_map,physical_map]
  rfl

end Naturality

section Actual
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open Agent57GraphAxis (physical_graph_open physical_graph_donor physical_graph_Q
  physical_graph_sum physical_graph_prod physical_graph_chart)
open Agent73CubicRulingClosure (obstruction cubic_difference_zero_iff)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Both actual graph-root zeros, including every endpoint unit,
with no compatibility hypothesis. -/
theorem actual_endpoint_graph_zeros :
    K3 (physicalBase o) (rulingRatio (physicalBase o)) (graphRoot o)=0 ∧
    K3 (physicalBase o) (rulingRatio (physicalBase o)) (graphOther o)=0 := by
  let b := physicalBase o
  let p := rulingRatio b
  let x := graphRoot o
  let m := graphOther o
  let C := physical_graph_chart o 0 0
  have hRatio : Ea b+p*Ec b=0 := actual_boundary_ratio b C.graph C.donor C.ruling C.p0
  have hs : x+m= -cg b.physical := physical_graph_sum o
  have hp : x*m= -b.A := physical_graph_prod o
  have hM := endpoint_other_units o
  have hX := endpoint_root_units o
  constructor
  · exact K3_at_graph_endpoint b C.graph p x m hs hp hRatio
      (physical_graph_donor o) (physical_graph_Q o) C.r
      hM.leading hM.evenDen hM.oddDen hM.oddScale hM.source hM.donor
  · exact K3_at_graph_endpoint b C.graph p m x
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) hRatio
      (physical_graph_donor o) (physical_graph_Q o) C.r
      hX.leading hX.evenDen hX.oddDen hX.oddScale hX.source hX.donor

theorem actual_graph_obstruction_zero :
    obstruction (physicalBase o) (rulingRatio (physicalBase o))=0 := by
  let b := physicalBase o
  let p := rulingRatio b
  let x := graphRoot o
  let m := graphOther o
  have hs : x+m= -cg b.physical := physical_graph_sum o
  have hp : x*m= -b.A := physical_graph_prod o
  have hx : qscalar b x= -(0:L o)*rulingD p x := by
    unfold qscalar
    simp only [neg_zero,zero_mul]
    linear_combination x*hs-hp
  have hm : qscalar b m= -(0:L o)*rulingD p m := by
    unfold qscalar
    simp only [neg_zero,zero_mul]
    linear_combination m*hs-hp
  obtain ⟨h0,h1⟩ := actual_endpoint_graph_zeros o
  apply (cubic_difference_zero_iff b p x m 0 (distinct o) hx hm).mp
  change rulingD p m • K3 b p x-rulingD p x • K3 b p m=0
  rw [show K3 b p x=0 from h0,show K3 b p m=0 from h1,smul_zero,smul_zero,sub_self]

/-- The root-free obstruction in the independent original generic
source is zero by an injective characteristic-zero extension. -/
theorem actual_obstruction_zero :
    obstruction Agent30OddRankSource.base
      (rulingRatio Agent30OddRankSource.base)=0 := by
  let o : Fin 2 := 0
  let f := baseFieldMap o
  have h := actual_graph_obstruction_zero o
  have he := endpoint_obstruction_map f base (rulingRatio base)
  rw [ratio_map f] at he
  change (obstruction base (rulingRatio base)).map f=
    obstruction (physicalBase o) (rulingRatio (physicalBase o)) at he
  rw [h] at he
  ext i j
  apply f.injective
  have hij := congrFun (congrFun he i) j
  simpa only [Matrix.map_apply,Matrix.zero_apply,map_zero] using hij

/-- Unconditional cubic ruling closure in the actual ordered
source. No cross zeros, quadratic closure, or odd zeros assumed. -/
theorem actual_cubic_ruling_closure : Agent44OddClosure.CubicRulingClosure :=
  Agent73CubicRulingClosure.actual_cubic_of_obstruction actual_obstruction_zero

end Actual
end
end Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
