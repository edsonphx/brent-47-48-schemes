import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Geometry.GenericCompatibleComponent
import Brent.Paper2.Nonlinear.ReceivingZeroSection

/-! Instantiate the rational zero section on the actual generic graph
base. In particular its determinant equation holds in the rational
function field, before any reciprocal boundary specialization. -/
namespace Brent.Paper2.Geometry.GenericZeroSection
open scoped BigOperators
open Nonlinear RegularAt Residual RelativeFrame RelativeTransport
open AbsoluteRawDescent AbsoluteGraphDescent
open AbsoluteParameterDominance (F genericBase)
open GenericCubicLocal
open Receiving PhysicalSource
open Receiving.GraphReflection (GraphOpen)
noncomputable section
local instance : DecidableEq F := Classical.decEq F
local notation "b" => genericBase
local notation "b₀" => Receiving.anchorBase

theorem graph_regular : MatAt ctx (graphY b.A b.T b.z b.y b.c)
    (graphY b₀.A b₀.T b₀.z b₀.y b₀.c) := by
  unfold graphY
  exact matrix_add ctx (matrix_smul ctx z_regular rawP_regular)
    (matrix_smul ctx y_regular rawQ_regular)

theorem oddGraph_regular : MatAt ctx
    (GraphReflection.had b.physical (graphY b.A b.T b.z b.y b.c))
    (GraphReflection.had b₀.physical (graphY b₀.A b₀.T b₀.z b₀.y b₀.c)) := by
  intro i j
  exact RegularAt.mul ctx (graph_regular i j) (had_regular i j)

theorem g1_regular : At ctx (ActualGraph.g1 b.A b.T b.z b.y)
    (ActualGraph.g1 b₀.A b₀.T b₀.z b₀.y) := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hy := y_regular
  unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  repeat' first
    | assumption
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | apply RegularAt.div
    | apply RegularAt.nat
    | apply RegularAt.int
    | exact RegularAt.one _
    | exact RegularAt.zero _
    | decide

theorem graphOpen : GraphOpen b := by
  obtain ⟨hB,hBo,hV,hVo,hJ,hh,hd,ha,hbv,hlv⟩ := gauge_regular
  have hF : At ctx (GraphReflection.F b.physical) (GraphReflection.F b₀.physical) := by
    have hA := A_regular
    have hT := T_regular
    have hz := z_regular
    have hw := w_regular
    unfold GraphReflection.F GraphReflection.hn GraphReflection.dn
      GraphReflection.BN Receiving.tr Receiving.det PhysicalSource.L
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    repeat' first
      | assumption
      | apply RegularAt.add
      | apply RegularAt.sub
      | apply RegularAt.neg
      | apply RegularAt.mul
      | apply RegularAt.pow
      | apply RegularAt.nat
      | apply RegularAt.int
      | exact RegularAt.one _
      | exact RegularAt.zero _
  have hN : At ctx (GraphReflection.lvN b.physical) (GraphReflection.lvN b₀.physical) := by
    have hA := A_regular
    have hT := T_regular
    have hz := z_regular
    have hw := w_regular
    unfold GraphReflection.lvN GraphReflection.hn GraphReflection.dn
      GraphReflection.BN Receiving.tr Receiving.det PhysicalSource.L
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    repeat' first
      | assumption
      | apply RegularAt.add
      | apply RegularAt.sub
      | apply RegularAt.neg
      | apply RegularAt.mul
      | apply RegularAt.pow
      | apply RegularAt.nat
      | apply RegularAt.int
      | exact RegularAt.one _
      | exact RegularAt.zero _
  exact ⟨generic_unitOpen,
    scalar_ne (RegularAt.add ctx A_regular T_regular) (by decide),
    scalar_ne (RegularAt.sub ctx A_regular T_regular) (by decide),
    scalar_ne (RegularAt.add ctx T_regular (RegularAt.one ctx)) (by decide),
    scalar_ne g1_regular (by decide),
    determinant_ne graph_regular (by decide),
    determinant_ne oddGraph_regular (by decide),
    scalar_ne hF (by decide),scalar_ne hN (by decide),
    determinant_ne (matrix_mul ctx hV hJ) (by decide),
    determinant_ne (matrix_mul ctx hVo hJ) (by decide)⟩

theorem B01_ne : (gauge b).B 0 1≠0 :=
  scalar_ne (gauge_regular.1 0 1) (by decide)
theorem Q_ne : (Q b).det≠0 := determinant_ne Q_regular (by decide)

theorem inverseVertex_regular : MatAt ctx (inv ((gauge b).V*(gauge b).J))
    (inv ((gauge b₀).V*(gauge b₀).J)) := by
  obtain ⟨_,_,hV,_,hJ,_,_,_,_,_⟩ := gauge_regular
  exact matrix_inv ctx (matrix_mul ctx hV hJ) (by decide)

theorem inverseVertex10_ne : inv ((gauge b).V*(gauge b).J) 1 0≠0 :=
  scalar_ne (inverseVertex_regular 1 0) (by decide)

def zeroInput : Receiving.Input F := ZeroSection.input b

theorem zero_cubic : cubic (EtaArchive.actualSource b) zeroInput=0 :=
  ZeroSection.cubic_zero _ graphOpen B01_ne Q_ne generic_delta
    generic_intertwiner inverseVertex10_ne

theorem graph_shift (h : Fin 4) :
    OriginalTotal.graphShift b.A b.T b.c b.z b.y h=
      OriginalTotal.shiftFromPhysical b.physical h := by
  exact OriginalTotal.graph_shift_binding _ _ _ _ _ _
    graphOpen.physical.A graphOpen.physical.T graphOpen.physical.A1
    graphOpen.minus graphOpen.plus graphOpen.Tp graphOpen.physical.k
    graphOpen.physical.z graphOpen.physical.z1 graphOpen.physical.z2
    (scalar_ne y_regular (by decide)) graphOpen.physical.w graphOpen.physical.wz
    graphOpen.physical.G (scalar_ne c_regular (by decide)) graphOpen.g1 h

theorem vertex_flatten :
    Receiving.vertexFrame (gauge b)*
      lower (Receiving.aggregate (EtaArchive.actualSource b) zeroInput 0)=upperTensor b := by
  have hr : lower (Receiving.aggregate (EtaArchive.actualSource b) zeroInput 0)=
      flatten (receiving (EtaArchive.actualSource b) zeroInput) := by
    ext i j; fin_cases i <;> rfl
  rw [hr,Receiving.vertexFrame,← flatten_block_mix]
  ext i j
  exact congrFun (congrFun
    (ZeroSection.receiving_eq (EtaArchive.actualSource b) graphOpen B01_ne Q_ne i) _) _

theorem lowerFrame_vertex :
    lowerFrame b*Receiving.vertexFrame (gauge b)=1 := by
  have he := inv_left _ graphOpen.evenFrame
  have ho := inv_left _ graphOpen.oddFrame
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerFrame,Receiving.vertexFrame,Receiving.blockdiag,Matrix.mul_apply,
      Fin.sum_univ_four,Fin.ofNat] <;>
    first | exact congrFun (congrFun he _) _ | exact congrFun (congrFun ho _) _

theorem lowerFrame_ne : (lowerFrame b).det≠0 := by
  have h := congrArg Matrix.det lowerFrame_vertex
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact fun hz => zero_ne_one (by simpa [hz] using h)

theorem graphMatrix_ne : (graphMatrix b).det≠0 := by
  have he := graphOpen.evenGraph
  have ho := graphOpen.oddGraph
  have h1 : (OriginalTotal.graphEven b.A b.T b.c b.z b.y).det≠0 := he
  have h2 : (OriginalTotal.graphOdd b.A b.T b.c b.z b.y).det≠0 := by
    have hh : OriginalTotal.graphOdd b.A b.T b.c b.z b.y=
        (b.z+1)⁻¹ • GraphReflection.had b.physical (graphY b.A b.T b.z b.y b.c) := by
      ext i j
      simp [OriginalTotal.graphOdd,GraphReflection.had,graphY,OriginalTotal.graphEven,
        Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm,GraphBase.physical]
    rw [hh,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero graphOpen.physical.z1)) ho
  let L := Receiving.blockdiag
    (inv (OriginalTotal.graphEven b.A b.T b.c b.z b.y))
    (inv (OriginalTotal.graphOdd b.A b.T b.c b.z b.y))
  have hL : L*graphMatrix b=1 := by
    have he' := inv_left _ h1
    have ho' := inv_left _ h2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L,graphMatrix,OriginalTotal.graph,Receiving.blockdiag,Matrix.mul_apply,
        Fin.sum_univ_four,Fin.ofNat] <;>
      first | exact congrFun (congrFun he' _) _ | exact congrFun (congrFun ho' _) _
  have h := congrArg Matrix.det hL
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact fun hz => zero_ne_one (by simpa [hz] using h)

theorem lowerGraph_ne : (lowerGraph b).det≠0 := by
  rw [lowerGraph,Matrix.det_mul]
  exact mul_ne_zero lowerFrame_ne graphMatrix_ne

theorem inverse_lowerGraph :
    inv (lowerGraph b)=inv (graphMatrix b)*Receiving.vertexFrame (gauge b) := by
  apply inv_of_right
  rw [lowerGraph,Matrix.mul_assoc,← Matrix.mul_assoc (graphMatrix b),
    inv_right _ graphMatrix_ne,Matrix.one_mul,lowerFrame_vertex]

theorem zero_receiver :
    undoField b (full (Receiving.aggregate (EtaArchive.actualSource b) zeroInput 0))=
      stack (upperTensor b) (inv (graphMatrix b)*upperTensor b) := by
  unfold undoField
  change stack
    (upper (Receiving.aggregate (EtaArchive.actualSource b) zeroInput 0)+
      graphMatrix b*(inv (lowerGraph b)*
        lower (Receiving.aggregate (EtaArchive.actualSource b) zeroInput 0)))
    (inv (lowerGraph b)*lower (Receiving.aggregate (EtaArchive.actualSource b) zeroInput 0))=_
  rw [receiver_upper_zero,zero_add,inverse_lowerGraph,Matrix.mul_assoc,
    vertex_flatten,← Matrix.mul_assoc,inv_right _ graphMatrix_ne,Matrix.one_mul]

theorem zero_donor :
    undoField b (full (Receiving.aggregate (EtaArchive.actualSource b) zeroInput 1))=
      stack 0 (lowerTensor b-inv (graphMatrix b)*upperTensor b) := by
  let s := EtaArchive.actualSource b
  have hU := upper_add s zeroInput
  rw [receiver_upper_zero,zero_add,upper_total s graph_shift] at hU
  have hL := lower_add s zeroInput
  rw [lower_total s graph_shift] at hL
  have hL' : lower (Receiving.aggregate s zeroInput 1)=
      lowerGraph b*lowerTensor b-lower (Receiving.aggregate s zeroInput 0) := by
    rw [← hL]
    abel
  have hN : inv (lowerGraph b)*lower (Receiving.aggregate s zeroInput 0)=
      inv (graphMatrix b)*upperTensor b := by
    rw [inverse_lowerGraph,Matrix.mul_assoc,vertex_flatten]
  unfold undoField
  change stack (upper (Receiving.aggregate s zeroInput 1)+
      graphMatrix b*(inv (lowerGraph b)*lower (Receiving.aggregate s zeroInput 1)))
      (inv (lowerGraph b)*lower (Receiving.aggregate s zeroInput 1))=_
  rw [hL',Matrix.mul_sub,← Matrix.mul_assoc,inv_left _ lowerGraph_ne,Matrix.one_mul,hN,hU,
    Matrix.mul_sub,← Matrix.mul_assoc,inv_right _ graphMatrix_ne,Matrix.one_mul]
  congr 1
  abel

/-- Both full-field tensors of the rational section are precisely
the two tensors occurring in the reciprocal chart. -/
theorem zero_physical (g : Fin 2) :
    undoField b (full (Receiving.aggregate (EtaArchive.actualSource b) zeroInput g))=
      if g=0 then stack (upperTensor b) (inv (graphMatrix b)*upperTensor b)
      else stack 0 (lowerTensor b-inv (graphMatrix b)*upperTensor b) := by
  fin_cases g
  · exact zero_receiver
  · exact zero_donor

end
end Brent.Paper2.Geometry.GenericZeroSection
