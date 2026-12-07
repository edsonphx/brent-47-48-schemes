import Brent.Paper2.Geometry.GenericZeroSection
import Brent.Paper2.Nonlinear.RegularOver
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Specialization inside the same irreducible receiving component.
The six graph coordinates are held in the coefficient field; u and
a are independent formal variables, shifted to the actual zero
section. The last variable is the simple Hensel root of the same
generic cubic. The injection of the eight-variable rational
function field is established before adjoining the root. -/
namespace Brent.Paper2.Geometry.GenericBoundaryArc
open scoped BigOperators
open Nonlinear Residual
open AbsoluteParameterDominance (Index P F genericBase genericU genericA)
open GenericReceivingNaturality RelativeTargetBinding
open GenericZeroSection (zeroInput zero_cubic Q_ne inverseVertex_regular graphOpen B01_ne)
open GenericCompatibleComponent (Component coefficient graph input)
open RelativeReceivingRoot (offset slope cubicPolynomial map_cubicPolynomial cubicPolynomial_eval)
open MvPowerSeries
noncomputable section
local instance : DecidableEq F := Classical.decEq F
local instance : Fact (Irreducible GenericCubicLocal.genericPolynomial) :=
  ⟨GenericCubicLocal.generic_irreducible⟩
local instance : CharZero Component :=
  CharZero.of_injective coefficient coefficient.injective

abbrev GraphP := MvPolynomial (Fin 6) Rat
abbrev Series := MvPowerSeries (Fin 2) F
abbrev ArcField := FractionRing Series
local instance : DecidableEq ArcField := Classical.decEq ArcField

def emb : Series →+* ArcField := algebraMap Series ArcField
def constants : F →+* ArcField := emb.comp MvPowerSeries.C
def rho : Series →+* F := constantCoeff

def graphCoefficients : GraphP →+* F :=
  (algebraMap P F).comp (MvPolynomial.rename (Sum.inl : Fin 6 → Index)).toRingHom

theorem graphCoefficients_injective : Function.Injective graphCoefficients :=
  (IsFractionRing.injective P F).comp
    (MvPolynomial.rename_injective _ Sum.inl_injective)

def splitVariables : P ≃+* MvPolynomial (Fin 2) GraphP :=
  (MvPolynomial.renameEquiv Rat (Equiv.sumComm (Fin 6) (Fin 2))).toRingEquiv.trans
    (MvPolynomial.sumRingEquiv Rat (Fin 2) (Fin 6))

def translate : MvPolynomial (Fin 2) F →+* MvPolynomial (Fin 2) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.X j+MvPolynomial.C (if j=0 then 0 else zeroInput.a))

def untranslate : MvPolynomial (Fin 2) F →+* MvPolynomial (Fin 2) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.X j-MvPolynomial.C (if j=0 then 0 else zeroInput.a))

theorem translate_injective : Function.Injective translate := by
  have h : untranslate.comp translate=RingHom.id _ := by
    apply MvPolynomial.hom_eq_hom
    · intro r; simp [untranslate,translate]
    · intro j; simp [untranslate,translate]
  intro p q hp
  have he := congrArg untranslate hp
  change (untranslate.comp translate) p=(untranslate.comp translate) q at he
  simpa [h] using he

def polynomialArc : P →+* Series :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp
    (translate.comp ((MvPolynomial.map graphCoefficients).comp splitVariables.toRingHom))

theorem polynomialArc_injective : Function.Injective polynomialArc := by
  apply Function.Injective.comp (MvPolynomial.coe_injective _ _)
  apply Function.Injective.comp translate_injective
  apply Function.Injective.comp
  · intro p q h
    ext e
    exact graphCoefficients_injective (by simpa only [MvPolynomial.coeff_map] using
      congrArg (MvPolynomial.coeff e) h)
  · exact splitVariables.injective

def fieldArc : F →+* ArcField :=
  IsFractionRing.lift ((IsFractionRing.injective Series ArcField).comp polynomialArc_injective)

theorem fieldArc_polynomial (p : P) :
    fieldArc (algebraMap P F p)=emb (polynomialArc p) :=
  IsFractionRing.lift_algebraMap _ _

theorem graph_constant (i : Fin 6) :
    fieldArc (algebraMap P F (MvPolynomial.X (.inl i)))=
      constants (algebraMap P F (MvPolynomial.X (.inl i))) := by
  rw [fieldArc_polynomial]
  simp [polynomialArc,splitVariables,translate,graphCoefficients,constants,
    MvPolynomial.sumRingEquiv,MvPolynomial.sumToIter_Xr]

theorem base_constant : mapBase fieldArc genericBase=mapBase constants genericBase := by
  simp only [genericBase,mapBase,graph_constant]

def uBar : Series := X 0
def aBar : Series := C zeroInput.a+X 1

theorem u_binding : fieldArc genericU=emb uBar := by
  rw [genericU,fieldArc_polynomial]
  congr 1
  simp [polynomialArc,splitVariables,translate,uBar,MvPolynomial.sumRingEquiv,
    MvPolynomial.sumToIter_Xl]

theorem a_binding : fieldArc genericA=emb aBar := by
  rw [genericA,fieldArc_polynomial]
  congr 1
  simp [polynomialArc,splitVariables,translate,aBar,MvPolynomial.sumRingEquiv,
    MvPolynomial.sumToIter_Xl,add_comm]

theorem u_mark : rho uBar=0 := by simp [rho,uBar]
theorem a_mark : rho aBar=zeroInput.a := by simp [rho,aBar]

open Receiving PhysicalSource
local notation "b" => genericBase
local notation "s" => GenericCubicLocal.genericSource
local notation "g" => Receiving.gauge b

def Sbar : Matrix (Fin 8) (Fin 8) Series :=
  (Q b).map C+uBar • (C (ruling b g 0) • (1 : Matrix (Fin 8) (Fin 8) Series)-
    C (ruling b g 1) • (Receiving.X b).map C)

def offsetBar : Matrix (Fin 8) (Fin 8) Series :=
  Sbar*(R b.physical 1).map C-(Q b).map C*(aBar • (D b.physical 1).map C)
def slopeBar : Matrix (Fin 8) (Fin 8) Series :=
  (slope s).map C
def pBar : Polynomial Series := cubicPolynomial offsetBar slopeBar

theorem Sbar_mark : Sbar.map rho=Q b := by
  simp [Sbar,Matrix.map_add,Matrix.map_smul,Matrix.map_sub,rho,u_mark]

theorem offsetBar_mark : offsetBar.map rho=offset s 0 zeroInput.a := by
  simp [offsetBar,Matrix.map_sub,Matrix.map_mul,Matrix.map_smul,Sbar_mark,
    rho,a_mark,offset,Receiving.S,cache_eq,GenericCubicLocal.genericSource]

theorem slopeBar_mark : slopeBar.map rho=slope s := by
  ext i j; simp [slopeBar,rho]

theorem pBar_mark : pBar.map rho=cubicPolynomial (offset s 0 zeroInput.a) (slope s) := by
  rw [pBar,map_cubicPolynomial,offsetBar_mark,slopeBar_mark]

theorem Sbar_binding :
    Sbar.map emb=Receiving.S (mapSource fieldArc s)
      ⟨fieldArc genericU,fieldArc genericA,0⟩ := by
  rw [u_binding]
  simp only [Sbar,Matrix.map_add,Matrix.map_smul,Matrix.map_sub,Matrix.map_one,
    ← Matrix.map_map]
  unfold Receiving.S
  rw [cache_eq]
  change (Q b).map constants+emb uBar •
    (constants (ruling b g 0) • 1-constants (ruling b g 1) • (Receiving.X b).map constants)=_
  rw [Q_map,X_map,ruling_map,ruling_map,gauge_map,base_constant]
  rfl

theorem polynomial_binding : GenericCubicLocal.genericPolynomial.map fieldArc=pBar.map emb := by
  rw [GenericCubicLocal.genericPolynomial,pBar,map_cubicPolynomial,map_cubicPolynomial,
    offset_map,slope_map,offsetBar,slopeBar,Matrix.map_sub,Matrix.map_mul,
    Matrix.map_mul,Matrix.map_smul,Sbar_binding,a_binding,← Matrix.map_map]
  congr 1
  · unfold offset
    simp only [mapSource]
    rw [base_constant]
    simp only [← Matrix.map_map]
    rw [Q_map,receiver_natural,donor_natural,physical_natural]
  · simp only [← Matrix.map_map,constants,slope_map]
    rfl

theorem zero_at_mark : (pBar.map rho).eval zeroInput.b=0 := by
  rw [pBar_mark,cubicPolynomial_eval]
  have he := RelativeReceivingRoot.pencil_identity (EtaArchive.actualSource b) zeroInput
  change Receiving.cubicMatrix (EtaArchive.actualSource b) zeroInput=
    offset s 0 zeroInput.a+zeroInput.b • slope s at he
  rw [← he]
  exact zero_cubic

/-- Exact nonvanishing of the last-coordinate derivative at the
generic rational zero section. This is a scalar unit certificate
at the original rank-84 rational graph point, not a new family
assumption. -/
theorem zero_derivative : (pBar.map rho).derivative.eval zeroInput.b≠0 := by
  have hE : RegularAt.MatAt GenericCubicLocal.ctx (ZeroSection.evenCorrection b)
      (ZeroSection.evenCorrection Receiving.anchorBase) := by
    obtain ⟨_,_,hV,_,_,_,_,_,_,_⟩ := GenericCubicLocal.gauge_regular
    exact RegularAt.matrix_mul GenericCubicLocal.ctx inverseVertex_regular
      (RegularAt.matrix_sub GenericCubicLocal.ctx (RegularAt.matrix_one GenericCubicLocal.ctx) hV)
  have ha : RegularAt.At GenericCubicLocal.ctx zeroInput.a
      (ZeroSection.input Receiving.anchorBase).a := hE 0 0
  have hb : RegularAt.At GenericCubicLocal.ctx zeroInput.b
      (ZeroSection.input Receiving.anchorBase).b := hE 1 0
  have h0 : RegularAt.MatAt GenericCubicLocal.ctx (offset s 0 zeroInput.a)
      (offset GenericCubicLocal.markedSource 0 (ZeroSection.input Receiving.anchorBase).a) := by
    simp only [offset,Receiving.S,cache_eq,zero_smul,add_zero]
    exact RegularAt.matrix_sub _ (RegularAt.matrix_mul _ GenericCubicLocal.Q_regular
      (GenericCubicLocal.receiver_regular 1))
      (RegularAt.matrix_mul _ GenericCubicLocal.Q_regular
        (RegularAt.matrix_smul _ ha (GenericCubicLocal.donor_regular 1)))
  obtain ⟨L,hLe,hLm⟩ := RegularAt.matrix_lift _ h0
  obtain ⟨M,hMe,hMm⟩ := RegularAt.matrix_lift _ GenericCubicLocal.slope_regular
  obtain ⟨v,hve,hvm⟩ := hb
  let p := cubicPolynomial L M
  have he : GenericCubicLocal.ctx.emb (p.derivative.eval v)=
      (pBar.map rho).derivative.eval zeroInput.b := by
    dsimp only [p]
    rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,map_cubicPolynomial,
      hLe,hMe,hve,pBar_mark]
  have hm : GenericCubicLocal.ctx.mark (p.derivative.eval v)=
      (cubicPolynomial (offset GenericCubicLocal.markedSource 0
        (ZeroSection.input Receiving.anchorBase).a)
        (slope GenericCubicLocal.markedSource)).derivative.eval
          (ZeroSection.input Receiving.anchorBase).b := by
    dsimp only [p]
    rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,map_cubicPolynomial,
      hLm,hMm,hvm]
  exact GenericCubicLocal.scalar_ne ⟨_,he,hm⟩ (by decide)

theorem root_exists : ∃ v : Series, rho v=zeroInput.b ∧ pBar.eval v=0 := by
  let a := C zeroInput.b
  have hz : rho (pBar.eval a)=0 := by
    rw [← Polynomial.eval_map_apply]
    simpa [rho,a] using zero_at_mark
  have hu : IsUnit (rho (pBar.derivative.eval a)) := by
    rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map]
    exact isUnit_iff_ne_zero.mpr (by simpa [rho,a] using zero_derivative)
  obtain ⟨v,hv,hm⟩ := Spectral.AdicRoot.lift_simple_root pBar a hz hu
  exact ⟨v,by simpa [rho,a] using hm,hv⟩

def bBar : Series := Classical.choose root_exists
theorem b_mark : rho bBar=zeroInput.b := (Classical.choose_spec root_exists).1
theorem b_root : pBar.eval bBar=0 := (Classical.choose_spec root_exists).2

theorem component_root : GenericCubicLocal.genericPolynomial.eval₂ fieldArc (emb bBar)=0 := by
  rw [← Polynomial.eval_map,polynomial_binding,Polynomial.eval_map_apply,b_root,map_zero]

def componentArc : Component →+* ArcField :=
  AdjoinRoot.lift fieldArc (emb bBar) component_root

theorem componentArc_injective : Function.Injective componentArc :=
  componentArc.injective

theorem componentArc_base :
    mapBase componentArc graph=mapBase constants genericBase := by
  unfold graph mapBase
  simp only [GenericCompatibleComponent.coefficient,componentArc,AdjoinRoot.lift_of]
  exact base_constant

theorem componentArc_input :
    mapInput componentArc input=⟨emb uBar,emb aBar,emb bBar⟩ := by
  simp [input,mapInput,GenericCompatibleComponent.coefficient,componentArc,
    u_binding,a_binding]

def ctx : RegularOver.Context Series ArcField F :=
  ⟨emb,rho,IsFractionRing.injective Series ArcField,
    fun x hx => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)⟩

theorem constant_regular (x : F) : RegularOver.At ctx (constants x) x := by
  exact ⟨C x,rfl,by simp [rho]⟩

theorem u_regular : RegularOver.At ctx (emb uBar) 0 := ⟨uBar,rfl,u_mark⟩
theorem a_regular : RegularOver.At ctx (emb aBar) zeroInput.a := ⟨aBar,rfl,a_mark⟩
theorem b_regular : RegularOver.At ctx (emb bBar) zeroInput.b := ⟨bBar,rfl,b_mark⟩

end
end Brent.Paper2.Geometry.GenericBoundaryArc
