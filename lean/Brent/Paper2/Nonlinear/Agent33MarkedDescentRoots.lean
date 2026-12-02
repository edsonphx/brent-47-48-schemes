import Brent.Paper2.Residual.RelativeReceivingRoot
import Brent.Paper2.Nonlinear.Agent27RankSource
import Mathlib.FieldTheory.AlgebraicClosure

/-! The ordered auxiliary roots of the actual moving pencil.
The root chosen by RelativeReceivingRoot is the receiving coordinate b,
not an auxiliary root. Work in an algebraic closure of the actual field,
so descent uses an injective field map, not a choice of residue map. -/
namespace Brent.Paper2.Nonlinear.Agent33MarkedDescentRoots
open Residual
open RelativeSourceSubstitution (K Source ctx)
open RelativeGraphSource (movingBase ne_of_regular)
open RelativeReceivingRoot (actualInput actualSource)
open Receiving
open scoped BigOperators
noncomputable section

abbrev GenericPolynomial := Agent27RankSource.P
abbrev GenericField := Agent27RankSource.K
abbrev FormalSource := Source
abbrev FormalField := K
abbrev Extension := AlgebraicClosure FormalField

def inclusion : FormalField →+* Extension := algebraMap _ _
theorem inclusion_injective : Function.Injective inclusion := inclusion.injective

def p0 : FormalField := ruling movingBase (gauge movingBase) 0
def p1 : FormalField := ruling movingBase (gauge movingBase) 1
def cg : FormalField := PhysicalSource.cg movingBase.physical
def rootSum : FormalField := -cg-actualInput.u*p1
def rootProduct : FormalField := actualInput.u*p0-movingBase.A
def discriminant : FormalField := rootSum^2-4*rootProduct

private theorem p0_regular :
    RegularAt.At ctx p0 (ruling anchorBase (gauge anchorBase) 0) :=
  RelativeReceivingRoot.ruling_regular 0

private theorem p1_regular :
    RegularAt.At ctx p1 (ruling anchorBase (gauge anchorBase) 1) :=
  RelativeReceivingRoot.ruling_regular 1

private theorem sum_regular :
    RegularAt.At ctx rootSum
      (-PhysicalSource.cg anchorBase.physical-anchorInput.u*ruling anchorBase (gauge anchorBase) 1) :=
  RegularAt.sub ctx (RegularAt.neg ctx RelativeMovingRegular.cg_regular)
    (RegularAt.mul ctx RelativeReceivingRoot.U_regular p1_regular)

private theorem product_regular :
    RegularAt.At ctx rootProduct
      (anchorInput.u*ruling anchorBase (gauge anchorBase) 0-anchorBase.A) :=
  RegularAt.sub ctx (RegularAt.mul ctx RelativeReceivingRoot.U_regular p0_regular)
    RelativeMovingRegular.A_regular

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p0_nonzero : p0 ≠ 0 :=
  ne_of_regular p0_regular (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem discriminant_nonzero : discriminant ≠ 0 :=
  ne_of_regular (RegularAt.sub ctx (RegularAt.pow ctx sum_regular 2)
    (RegularAt.mul ctx (RegularAt.nat ctx 4) product_regular)) (by decide)

theorem square_root_exists : ∃ d : Extension, d^2=inclusion discriminant :=
  IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < (2 : Nat))

def delta : Extension := Classical.choose square_root_exists
theorem delta_sq : delta^2=inclusion discriminant :=
  Classical.choose_spec square_root_exists

theorem delta_nonzero : delta ≠ 0 := by
  intro h
  have hz : inclusion discriminant=0 := by rw [← delta_sq,h,zero_pow (by decide)]
  exact discriminant_nonzero (inclusion_injective (by simpa using hz))

def ell : Extension := (inclusion rootSum+delta)/2
def emm : Extension := (inclusion rootSum-delta)/2

theorem root_sum : ell+emm=inclusion rootSum := by
  unfold ell emm
  ring

theorem root_product : ell*emm=inclusion rootProduct := by
  have h := delta_sq
  rw [discriminant,map_sub,map_pow,map_mul,map_ofNat] at h
  unfold ell emm
  linear_combination -h/4

theorem roots_distinct : ell ≠ emm := by
  intro h
  apply delta_nonzero
  unfold ell emm at h
  linear_combination h

theorem root_sum_actual :
    ell+emm= -inclusion cg-inclusion actualInput.u*inclusion p1 := by
  rw [root_sum,rootSum,map_sub,map_neg,map_mul]

theorem root_product_actual :
    ell*emm=inclusion actualInput.u*inclusion p0-inclusion movingBase.A := by
  rw [root_product,rootProduct,map_sub,map_mul]

def ratio : FormalField := p1/p0

private theorem ratio_regular :
    RegularAt.At ctx ratio
      (ruling anchorBase (gauge anchorBase) 1/ruling anchorBase (gauge anchorBase) 0) :=
  RegularAt.div ctx p1_regular p0_regular (by
    set_option maxRecDepth 1000000 in
    set_option maxHeartbeats 0 in
    decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem mobius_nonzero : ratio*cg+movingBase.A*ratio^2-1≠0 :=
  ne_of_regular (RegularAt.sub ctx
    (RegularAt.add ctx (RegularAt.mul ctx ratio_regular RelativeMovingRegular.cg_regular)
      (RegularAt.mul ctx RelativeMovingRegular.A_regular (RegularAt.pow ctx ratio_regular 2)))
    (RegularAt.one ctx)) (by decide)

theorem companion_den_nonzero : 1+inclusion ratio*ell≠0 := by
  intro hz
  have hp : inclusion p0≠0 := fun h => p0_nonzero
    (inclusion_injective (by simpa using h))
  have hr : inclusion ratio*inclusion p0=inclusion p1 := by
    rw [ratio,map_div₀,div_mul_cancel₀ _ hp]
  have hm : inclusion ratio*inclusion cg+
      inclusion movingBase.A*(inclusion ratio)^2-1≠0 := by
    intro h
    apply mobius_nonzero
    apply inclusion_injective
    simpa only [map_sub,map_add,map_mul,map_pow,map_one,map_zero] using h
  apply hm
  have hs := root_sum_actual
  have ht := root_product_actual
  linear_combination
    (inclusion ratio)*hs -
    (inclusion ratio)^2*ht -
    inclusion actualInput.u*inclusion ratio*hr -
    (1+inclusion ratio*emm)*hz

theorem companion_binding :
    emm=Agent27RankSource.companion (inclusion movingBase.A)
      (inclusion cg) (inclusion ratio) ell := by
  have hp : inclusion p0≠0 := fun h => p0_nonzero
    (inclusion_injective (by simpa using h))
  have hd : 1+(inclusion p1/inclusion p0)*ell≠0 := by
    simpa only [ratio,map_div₀] using companion_den_nonzero
  simpa only [ratio,map_div₀] using
    (Agent27RankSource.companion_unique (inclusion movingBase.A) (inclusion cg)
      (inclusion p0) (inclusion p1) ell emm (inclusion actualInput.u)
      hp hd root_sum_actual root_product_actual)

def chartLeft : Extension := inclusion actualInput.a+inclusion actualInput.b*ell
def chartRight : Extension := inclusion actualInput.a+inclusion actualInput.b*emm

theorem chart_difference : chartRight-chartLeft=inclusion actualInput.b*(emm-ell) := by
  unfold chartRight chartLeft
  ring

theorem recover_b :
    (chartRight-chartLeft)/(emm-ell)=inclusion actualInput.b := by
  rw [chart_difference,mul_div_cancel_right₀ _ (sub_ne_zero.mpr roots_distinct.symm)]

theorem recover_a :
    (emm*chartLeft-ell*chartRight)/(emm-ell)=inclusion actualInput.a := by
  apply (div_eq_iff (sub_ne_zero.mpr roots_distinct.symm)).mpr
  unfold chartLeft chartRight
  ring

/-- Polynomial evaluation is always legitimate; no fraction-field map
is declared. In particular, the seventh value is ell, not receivingB. -/
def actualCoordinates : Fin 7 → Extension :=
  ![inclusion movingBase.A,inclusion movingBase.T,inclusion movingBase.s,
    inclusion movingBase.r,inclusion movingBase.z,inclusion movingBase.y,ell]

def specialize : GenericPolynomial →+* Extension :=
  MvPolynomial.eval₂Hom (Int.castRingHom Extension) actualCoordinates

theorem specialize_X (i : Fin 7) :
    specialize (MvPolynomial.X i)=actualCoordinates i := by simp [specialize]

theorem specialize_generic_zero (n : GenericPolynomial)
    (h : algebraMap GenericPolynomial GenericField n=0) : specialize n=0 := by
  have hn : n=0 := IsFractionRing.injective GenericPolynomial GenericField
    (by simpa using h)
  rw [hn,map_zero]

end
end Brent.Paper2.Nonlinear.Agent33MarkedDescentRoots
