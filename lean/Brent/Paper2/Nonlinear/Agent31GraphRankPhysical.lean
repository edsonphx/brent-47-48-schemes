import Brent.Paper2.Nonlinear.Agent31GraphRankOdd
import Brent.Paper2.Nonlinear.Agent28OddJetCoefficients
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryOperator

/-! Physical base change into the selected graph component. The
source is rebuilt from the six graph coordinates; the seventh
generic indeterminate is never used as either graph root. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankPhysical
open scoped BigOperators
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankCross
open Receiving (GraphBase)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

instance graphCharZero : CharZero (L o) where
  cast_injective := by
    intro a b h
    apply Nat.cast_injective (R:=K)
    apply baseFieldMap_inj o
    simpa only [map_natCast] using h

def mapBase {F G : Type*} (f : F → G) (b : GraphBase F) : GraphBase G :=
  ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.y⟩

def mapPhysical {F G : Type*} (f : F → G) (b : PhysicalSource.Base F) :
    PhysicalSource.Base G := ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.w⟩

def physicalBase : GraphBase (L o) := mapBase (baseFieldMap o) base

section BaseChange
variable {F G : Type*} [Field F] [Field G]
variable (f : F →+* G)
local instance : DecidableEq F := Classical.decEq _
local instance : DecidableEq G := Classical.decEq _

theorem physical_map (b : GraphBase F) :
    (mapBase f b).physical=mapPhysical f b.physical := by
  simp [mapBase,mapPhysical,Receiving.GraphBase.physical,
    OriginalTotal.physicalBase,map_div₀]

theorem cg_map (b : PhysicalSource.Base F) :
    PhysicalSource.cg (mapPhysical f b)=f (PhysicalSource.cg b) := by
  simp [PhysicalSource.cg,mapPhysical,map_div₀]

theorem donor_map (b : PhysicalSource.Base F) (h : Fin 4) :
    PhysicalSource.D (mapPhysical f b) h=(PhysicalSource.D b h).map f := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [PhysicalSource.D,PhysicalSource.graded,PhysicalSource.donor,
      PhysicalSource.diag,PhysicalSource.H,PhysicalSource.Hpoly,
      PhysicalSource.H0,PhysicalSource.H1,PhysicalSource.sourceDen,
      PhysicalSource.oddSign,PhysicalSource.columnSign,PhysicalSource.flip,
      PhysicalSource.flipT,PhysicalSource.E,PhysicalSource.Eraw,
      PhysicalSource.G,PhysicalSource.G0,PhysicalSource.f,PhysicalSource.W,
      PhysicalSource.L,PhysicalSource.k,mapPhysical,Matrix.map_apply,
      Matrix.sub_apply,map_div₀]

theorem receiver_map (b : PhysicalSource.Base F) (h : Fin 4) :
    PhysicalSource.R (mapPhysical f b) h=(PhysicalSource.R b h).map f := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [PhysicalSource.R,PhysicalSource.graded,PhysicalSource.receiver,
      PhysicalSource.diag,PhysicalSource.H,PhysicalSource.Hpoly,
      PhysicalSource.H0,PhysicalSource.H1,PhysicalSource.sourceDen,
      PhysicalSource.oddSign,PhysicalSource.columnSign,PhysicalSource.flip,
      PhysicalSource.flipT,PhysicalSource.pair,PhysicalSource.Eprime,
      PhysicalSource.reflectScale,PhysicalSource.Eraw,PhysicalSource.G,
      PhysicalSource.G0,PhysicalSource.f,PhysicalSource.W,PhysicalSource.L,
      PhysicalSource.k,mapPhysical,Matrix.map_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,map_div₀,map_inv₀]

theorem omega_map (b : PhysicalSource.Base F) :
    PhysicalSource.Om (mapPhysical f b)=(PhysicalSource.Om b).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PhysicalSource.Om,PhysicalSource.graded,PhysicalSource.omega,
      PhysicalSource.flip,mapPhysical,Matrix.map_apply]

theorem smul_map {n : Nat} (a : F) (M : Matrix (Fin n) (Fin n) F) :
    (a • M).map f=f a • M.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]

theorem sub_map {n : Nat} (M N : Matrix (Fin n) (Fin n) F) :
    (M-N).map f=M.map f-N.map f := by
  ext i j
  simp [Matrix.map_apply,Matrix.sub_apply]

theorem one_map {n : Nat} :
    (1 : Matrix (Fin n) (Fin n) F).map f=1 := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]

theorem inv_map {n : Nat} (M : Matrix (Fin n) (Fin n) F)
    (h : M.det≠0) : Receiving.inv (M.map f)=(Receiving.inv M).map f := by
  apply Receiving.inv_of_left
  have h' := congrArg (fun N : Matrix (Fin n) (Fin n) F => N.map f)
    (Receiving.inv_left M h)
  simpa only [Matrix.map_mul,one_map f] using h'

theorem X_map (b : GraphBase F) (h : (PhysicalSource.D b.physical 1).det≠0) :
    Receiving.X (mapBase f b)=(Receiving.X b).map f := by
  simp only [Receiving.X,Receiving.cache_eq,physical_map,donor_map,
    Matrix.map_mul,inv_map f _ h]

theorem Q_map (b : GraphBase F) (h : (PhysicalSource.D b.physical 1).det≠0) :
    Receiving.Q (mapBase f b)=(Receiving.Q b).map f := by
  simp only [Receiving.Q,Receiving.cache_eq,X_map f b h,physical_map,cg_map,
    sub_map,smul_map,Matrix.map_mul,one_map,mapBase]

theorem Z_map (b : GraphBase F) (h : (PhysicalSource.D b.physical 1).det≠0) :
    PhysicalReference.weightedZ (mapBase f b)=(PhysicalReference.weightedZ b).map f := by
  simp only [PhysicalReference.weightedZ,Receiving.cache_eq,physical_map,
    receiver_map,omega_map,donor_map,Q_map f b h,Matrix.map_mul]
  rfl
end BaseChange

theorem donor1_ne : (PhysicalSource.D base.physical 1).det≠0 := by
  have h := transport_at o (ModularRegularAt.matrix_det (ctx o)
    (Agent27RankPhysical.donor_regular o 1))
  exact fun hz => regular_ne o h (by decide) (by rw [hz,map_zero])

theorem sourceR_binding (h : Fin 4) :
    sourceR o h=PhysicalSource.R (physicalBase o).physical h := by
  rw [physicalBase,physical_map,receiver_map]
  rfl

theorem sourceOm_binding :
    sourceOm o=PhysicalSource.Om (physicalBase o).physical := by
  rw [physicalBase,physical_map,omega_map]
  rfl

theorem sourceZ_binding :
    sourceZ o=PhysicalReference.weightedZ (physicalBase o) := by
  rw [physicalBase,Z_map (baseFieldMap o) base (donor1_ne o)]
  rfl

theorem graphA_binding : graphA o=(physicalBase o).physical.A :=
  A_physical o

theorem graphCg_binding : graphCg o=PhysicalSource.cg (physicalBase o).physical := by
  rw [physicalBase,physical_map,cg_map]
  exact cg_physical o

theorem actual_reference (x : L o) :
    reference o x=CrossPolynomialOperator.physicalRef (physicalBase o) x := by
  simp only [reference,CrossPolynomialOperator.physicalRef,
    refR,refU,refJ0,refJ1,refA,refS,refB,sourceR_binding,
    sourceOm_binding,sourceZ_binding,PhysicalReference.refR,
    PhysicalReference.refU,PhysicalReference.refJ0,PhysicalReference.refJ1,
    PhysicalReference.refA,PhysicalReference.refS,PhysicalReference.refB]

theorem actual_cross_data :
    graphData o=CrossPolynomialOperator.physicalData (physicalBase o)
      (graphRoot o) (graphOther o) := by
  simp only [graphData,CrossPolynomialOperator.physicalData,actual_reference,
    graphA_binding]

theorem physical_root_left :
    graphRoot o*graphRoot o+PhysicalSource.cg (physicalBase o).physical*graphRoot o-
      (physicalBase o).physical.A=0 := by
  rw [← graphCg_binding,← graphA_binding]
  exact graph_root_equation o

theorem physical_root_right :
    graphOther o*graphOther o+PhysicalSource.cg (physicalBase o).physical*graphOther o-
      (physicalBase o).physical.A=0 := by
  rw [← graphCg_binding,← graphA_binding]
  exact graph_other_equation o

end
end Brent.Paper2.Nonlinear.Agent31GraphRankPhysical
