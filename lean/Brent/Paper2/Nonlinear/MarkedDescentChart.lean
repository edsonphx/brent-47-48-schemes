import Brent.Paper2.Nonlinear.MarkedDescentPencils
import Brent.Paper2.Residual.ActualReceiverFinalComposition

/-! Evaluate generic reduced coefficients at the actual Hensel root. -/
namespace Brent.Paper2.Nonlinear.MarkedDescentChart
open MarkedDescentRoots MarkedDescentField
open MarkedDescentNaturality MarkedDescentPencils
open Residual RelativeReceivingRoot RelativeGraphSource
open Receiving PhysicalSource PhysicalReference
open Receiving.ActualNumerators Receiving.ActualCrossReduction
open Receiving.ActualCrossQuotient Receiving.ActualCubic
open RankSource (base firstRoot secondRoot)
open OrderedCoverPhysicalUnits (orderedInput)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

abbrev M := Matrix (Fin 8) (Fin 8) Extension
def gs : Receiving.Source GenericField := EtaArchive.actualSource base
def gv : Input GenericField := orderedInput 0 0
def es : Receiving.Source Extension := EtaArchive.actualSource extBase
def ev : Input Extension := mapInput inclusion actualInput
def V (h : Fin 4) : M := (ActualReceiverRemainder.value h).map inclusion

theorem source_generic : mapSource genericMap gs=es := by
  rw [gs,source_map,generic_base_binding,es]
theorem source_actual : mapSource inclusion actualSource=es :=
  source_map inclusion movingBase

theorem input_u : (mapInput genericMap gv).u=ev.u := by
  change genericMap ((firstRoot*secondRoot+base.A)/ruling base (gauge base) 0)=
    inclusion actualInput.u
  rw [map_div₀,map_add,map_mul,generic_first_binding,generic_second_binding,
    show genericMap base.A=inclusion movingBase.A from genericMap_x 0,
    actual_ruling_map,generic_base_binding,← actual_ruling_map inclusion movingBase,
    root_product_actual]
  change (inclusion actualInput.u*inclusion p0-inclusion movingBase.A+
    inclusion movingBase.A)/inclusion p0=_
  have hp : inclusion p0≠0 := fun h => p0_nonzero
    (inclusion_injective (by simpa using h))
  field_simp [hp]

theorem value_binding (h : Fin 4) : V h=receiving es ev h := by
  unfold V ActualReceiverRemainder.value ev
  rw [receiving_map,source_actual]

theorem generic_open : OpenChart base gv firstRoot secondRoot :=
  OrderedCoverPhysicalUnits.actual_openChart 0 0

theorem physical_open_ext : UnitOpen extBase.physical := by
  have h := generic_open.graph.physical
  rw [← generic_base_binding,← physical_map]
  constructor <;>
    first
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.A
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.T
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.A1
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.k
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.sr
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.sr1
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.z
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.z1
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.z2
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.w
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.wz
    | simpa [mapPhysical,PhysicalSource.k,PhysicalSource.G,PhysicalSource.G0] using generic_den_nonzero h.G

theorem donor_ext : (D extBase.physical 1).det≠0 := by
  simpa only [determinant_map,D_map,physical_map,generic_base_binding] using
    generic_den_nonzero (OrderedCoverPhysicalUnits.donor_reference 0)
theorem omega_ext : (Om extBase.physical).det≠0 := by
  simpa only [determinant_map,Om_map,physical_map,generic_base_binding] using
    generic_den_nonzero (OrderedCoverPhysicalUnits.omega_nonzero 0)

theorem shift_map (b : GraphBase GenericField) (x : GenericField) :
    (shift (Receiving.X b) x).map genericMap=
      shift (Receiving.X (mapGraph genericMap b)) (genericMap x) := by
  simp [shift,Matrix.map_one]
theorem shift_left : (shift (Receiving.X extBase) ell).det≠0 := by
  simpa only [determinant_map,shift_map,generic_base_binding,generic_first_binding] using
    generic_den_nonzero generic_open.shiftL
theorem shift_right : (shift (Receiving.X extBase) emm).det≠0 := by
  simpa only [determinant_map,shift_map,generic_base_binding,generic_second_binding] using
    generic_den_nonzero generic_open.shiftR
theorem reference_left : (refR extBase ell).det≠0 := by
  simpa only [determinant_map,refR_map,generic_base_binding,generic_first_binding] using
    generic_den_nonzero generic_open.refL
theorem reference_right : (refR extBase emm).det≠0 := by
  simpa only [determinant_map,refR_map,generic_base_binding,generic_second_binding] using
    generic_den_nonzero generic_open.refR
theorem gram_left : ((refR extBase ell).transpose*Om extBase.physical).det≠0 := by
  rw [Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero reference_left omega_ext
theorem gram_right : ((refR extBase emm).transpose*Om extBase.physical).det≠0 := by
  rw [Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero reference_right omega_ext

theorem sum_ext : ell+emm= -PhysicalSource.cg extBase.physical-
    ev.u*ruling extBase (gauge extBase) 1 := by
  simpa only [cg,p1,ev,mapInput,extBase,cg_map,physical_map,actual_ruling_map] using root_sum_actual
theorem product_ext : ell*emm=ev.u*ruling extBase (gauge extBase) 0-extBase.A := by
  simpa only [p0,ev,mapInput,extBase,actual_ruling_map,mapGraph] using root_product_actual
theorem cubic_ext : Receiving.cubic es ev=0 := by
  have h := congrArg inclusion actual_cubic
  rw [cubic_map,source_actual,map_zero] at h
  exact h
theorem intertwiner_ext : (CubicBalance.blockAt (CubicBalance.intertwiner extBase) 0 1).det≠0 := by
  have h := generic_den_nonzero generic_open.intertwiner
  rw [determinant_map] at h
  have hm : (CubicBalance.blockAt (CubicBalance.intertwiner base) 0 1).map genericMap=
      CubicBalance.blockAt (CubicBalance.intertwiner extBase) 0 1 := by
    have ht : (CubicBalance.intertwiner base).map genericMap=CubicBalance.intertwiner extBase := by
      simp [CubicBalance.intertwiner,Matrix.map_mul,generic_base_binding]
    ext i j
    exact congrFun (congrFun ht _) _
  rwa [hm] at h

theorem chart_cubic :
    CubicReduction.eval (CubicReduction.mapCoeff genericMap
      (chartCoeff base firstRoot secondRoot)) chartLeft chartRight=0 := by
  rw [chartCoeff_map,generic_base_binding,generic_first_binding,generic_second_binding]
  exact actual_on_chart es ev ell emm physical_open_ext
    (ActualDonorUnits.delta_of_reference _ physical_open_ext donor_ext)
    intertwiner_ext roots_distinct sum_ext product_ext shift_left shift_right
    gram_left gram_right cubic_ext

def Hl : M := liftAffine genericMap (evenAffine base firstRoot false) chartLeft chartRight
def Hm : M := liftAffine genericMap (evenAffine base secondRoot true) chartLeft chartRight
def Jl : M := liftAffine genericMap (inverseAffine base firstRoot false) chartLeft chartRight
def Jm : M := liftAffine genericMap (inverseAffine base secondRoot true) chartLeft chartRight
def N (h : Fin 2) : M :=
  liftAffine genericMap (oddAffine gs gv firstRoot secondRoot h) chartLeft chartRight

theorem even_binding :
    V 0+ell • V 1=Hl ∧ V 0+emm • V 1=Hm := by
  have h := PhysicalReference.receiving_pencils es ev ell emm physical_open_ext
    roots_distinct sum_ext product_ext donor_ext shift_left shift_right gram_left gram_right
  simp_rw [← value_binding] at h
  constructor
  · calc
      _ = refR extBase ell+chartLeft • refU extBase ell := h.1
      _ = Hl := by simp [Hl,liftAffine,evenAffine,refR_map,refU_map,generic_base_binding,generic_first_binding]
  · calc
      _ = refR extBase emm+chartRight • refU extBase emm := h.2
      _ = Hm := by simp [Hm,liftAffine,evenAffine,refR_map,refU_map,generic_base_binding,generic_second_binding]

def qoActual : Extension := inclusion (Receiving.qo actualSource actualInput)
theorem qo_binding : qoActual=Receiving.qo es ev := by
  rw [qoActual,qo_map,source_actual]
  rfl
theorem qo_nonzero : qoActual≠0 := by
  intro h
  apply ActualReceiverAffine.qo_nonzero
  exact inclusion_injective (by simpa [qoActual] using h)

theorem odd_binding_actual (h : Fin 2) : N h=qoActual • V (oddIndex h) := by
  have hm (k : Fin 3) :
      (oddAffine gs gv firstRoot secondRoot h k).map genericMap=
        oddAffine es ev ell emm h k := by
    rw [oddAffine_map,source_generic,generic_first_binding,generic_second_binding,
      oddAffine_u es _ ev input_u]
  unfold N liftAffine
  rw [hm,hm,hm]
  rw [qo_binding,value_binding]
  exact (ActualNumerators.odd_binding es ev ell emm roots_distinct sum_ext product_ext
    (qo_binding ▸ qo_nonzero) h).symm

def ql : Extension :=
  AffineReferenceInverse.q (genericMap (refS base firstRoot))
    (genericMap (refB base firstRoot)) chartLeft
def qm : Extension :=
  AffineReferenceInverse.q (genericMap (refS base secondRoot))
    (genericMap (refB base secondRoot)) chartRight

theorem inverse_left : Hl*Jl=ql • (1 : M) ∧ Jl*Hl=ql • (1 : M) := by
  have h := reference_lift genericMap base generic_open.graph.physical firstRoot chartLeft
    (CubicBalance.donorRefUnit _ generic_open.graph.physical generic_open.donor)
    (ActualRulingRatio.cgDen_ne base generic_open.graph) generic_open.r
    generic_open.refL generic_open.gramL
  simpa [Hl,Jl,ql,liftAffine,evenAffine,inverseAffine] using h
theorem inverse_right : Hm*Jm=qm • (1 : M) ∧ Jm*Hm=qm • (1 : M) := by
  have h := reference_lift genericMap base generic_open.graph.physical secondRoot chartRight
    (CubicBalance.donorRefUnit _ generic_open.graph.physical generic_open.donor)
    (ActualRulingRatio.cgDen_ne base generic_open.graph) generic_open.r
    generic_open.refR generic_open.gramR
  simpa [Hm,Jm,qm,liftAffine,evenAffine,inverseAffine] using h

/-- The exact generic physical reduced coefficient statements. -/
def CrossZeros : Prop :=
  (∀ h k, leftMatrix base gv firstRoot secondRoot h k=0) ∧
  (∀ h k, rightMatrix base gv firstRoot secondRoot h k=0)
def OddZeros : Prop :=
  Receiving.FinalRemainder.packed base gv firstRoot secondRoot=0

theorem cross_left (h : CrossZeros) (i : Fin 2) :
    CommutatorIdentities.cross Hm Jl (N i)=0 := by
  have he := left_lift genericMap generic_open OrderedCoverPhysicalUnits.actual_ccd_nonzero
    (OrderedCoverPhysicalUnits.receiver_reference 0) (OrderedCoverPhysicalUnits.omega_nonzero 0)
    i chartLeft chartRight chart_cubic
  change CommutatorIdentities.cross Hm Jl (N i)=_ at he
  rw [he]
  simp [liftFive,h.1]
theorem cross_right (h : CrossZeros) (i : Fin 2) :
    CommutatorIdentities.cross Hl Jm (N i)=0 := by
  have he := right_lift genericMap generic_open OrderedCoverPhysicalUnits.actual_ccd_nonzero
    (OrderedCoverPhysicalUnits.receiver_reference 0) (OrderedCoverPhysicalUnits.omega_nonzero 0)
    i chartLeft chartRight chart_cubic
  change CommutatorIdentities.cross Hl Jm (N i)=_ at he
  rw [he]
  simp [liftFive,h.2]

theorem odd_left (h : OddZeros) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 :=
  Receiving.FinalRemainder.physical_zero_of_packed genericMap generic_open
    OrderedCoverPhysicalUnits.actual_ccd_nonzero (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0) h 0 chartLeft chartRight chart_cubic
theorem odd_right (h : OddZeros) :
    CommutatorIdentities.odd (N 0) (N 1) Jm=0 :=
  Receiving.FinalRemainder.physical_zero_of_packed genericMap generic_open
    OrderedCoverPhysicalUnits.actual_ccd_nonzero (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0) h 1 chartLeft chartRight chart_cubic

end
end Brent.Paper2.Nonlinear.MarkedDescentChart
