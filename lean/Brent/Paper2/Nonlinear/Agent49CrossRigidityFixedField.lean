import Brent.Paper2.Nonlinear.Agent49CrossRigidityNaturality

/-! The fixed six-variable field is embedded independently of the
seventh ordered-root coordinate. The graph-root extension used by
the rank certificate embeds the seven-variable field, but the
polynomial and its multiplier are in the image of the smaller
six-variable field. -/
namespace Brent.Paper2.Nonlinear.Agent49CrossRigidityFixedField
open Receiving Receiving.Agent49CrossRigidity
open Receiving.Agent35CrossComplement
open Agent33MarkedDescentNaturality
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical
noncomputable section
local instance : DecidableEq K := Classical.decEq _

abbrev P6 := MvPolynomial (Fin 6) Int
abbrev F6 := FractionRing P6
local instance : DecidableEq F6 := Classical.decEq _

def includePoly : P6 →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i.castSucc)

def retractPoly : P →+* P6 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if h : i.val<6 then MvPolynomial.X ⟨i.val,h⟩ else 0)

theorem retract_include : retractPoly.comp includePoly=RingHom.id P6 := by
  ext i
  · simp [includePoly,retractPoly]
  · fin_cases i <;> simp [includePoly,retractPoly]

theorem include_injective : Function.Injective includePoly := by
  apply Function.LeftInverse.injective (g:=retractPoly)
  intro x
  exact DFunLike.congr_fun retract_include x

def intoKPolynomial : P6 →+* K := (algebraMap P K).comp includePoly

theorem intoKPolynomial_injective : Function.Injective intoKPolynomial :=
  (IsFractionRing.injective P K).comp include_injective

def intoK : F6 →+* K := IsFractionRing.lift intoKPolynomial_injective

def coord6 (i : Fin 6) : F6 := algebraMap P6 F6 (MvPolynomial.X i)

theorem coord6_map (i : Fin 6) : intoK (coord6 i)=x i.castSucc := by
  rw [coord6,intoK,IsFractionRing.lift_algebraMap]
  simp [intoKPolynomial,includePoly,x]

def fixedBase : GraphBase F6 :=
  ⟨coord6 0,coord6 1,coord6 2,coord6 3,coord6 4,coord6 5⟩

theorem fixedBase_map : mapGraph intoK fixedBase=base := by
  unfold mapGraph fixedBase base
  simp only [coord6_map]
  rfl

def intoGraph (o : Fin 2) : F6 →+* L o :=
  (baseFieldMap o).comp intoK

theorem fixedBase_graph (o : Fin 2) :
    mapGraph (intoGraph o) fixedBase=physicalBase o := by
  have he := congrArg (mapGraph (baseFieldMap o)) fixedBase_map
  exact he

theorem fixedPolynomial (h g k : Fin 2) (i j : Fin 4) :
    Polynomial.map intoK (actualCommonPoly fixedBase h g k i j)=
      actualCommonPoly base h g k i j := by
  rw [actualCommonPoly_map,fixedBase_map]

theorem fixedLeading (h g k : Fin 2) :
    (leading fixedBase h g k).map intoK=leading base h g k := by
  rw [leading_map,fixedBase_map]

theorem graphPolynomial (o : Fin 2) (h g k : Fin 2) (i j : Fin 4) :
    Polynomial.map (intoGraph o) (actualCommonPoly fixedBase h g k i j)=
      actualCommonPoly (physicalBase o) h g k i j := by
  classical
  rw [actualCommonPoly_map,fixedBase_graph]

theorem graphLeading (o : Fin 2) (h g k : Fin 2) :
    (leading fixedBase h g k).map (intoGraph o)=
      leading (physicalBase o) h g k := by
  classical
  rw [leading_map,fixedBase_graph]

/-- Genuine descent to the fixed six-variable field, followed by
extension to the generic seven-variable field. There is no
specialization of the seventh variable in a fraction field. -/
theorem generic_zero_of_graph_zero (o : Fin 2) (h g k : Fin 2)
    (hz : actualCommonPoly (physicalBase o) h g k=0) :
    actualCommonPoly base h g k=0 := by
  classical
  have hfixed : actualCommonPoly fixedBase h g k=0 :=
    actualCommonPoly_descend (intoGraph o) fixedBase h g k
      (by rw [fixedBase_graph]; exact hz)
  ext i j
  rw [← fixedPolynomial h g k i j,hfixed]
  simp

end
end Brent.Paper2.Nonlinear.Agent49CrossRigidityFixedField
