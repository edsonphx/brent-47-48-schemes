import Brent.Formal.PublicationHilbert
import Brent.Paper2.FieldLocalCompletion
import Brent.Paper2.IntegralLocalCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.ZMod

/-! Transport every successive maximal-adic quotient from the original
marked local rings to their proved completion models. The completion
comparison below uses the exact kernel of each evaluation, not
cofinality alone; a rectangular-filtration quotient is not substituted
for an individual maximal-adic degree. -/
namespace Brent.Paper2.PublicationHilbert
open Brent.Formal Brent.Formal.MixedAdicCompleteness IsLocalRing
open scoped BigOperators
noncomputable section

section Layers
variable {R S : Type*} [CommRing R] [CommRing S]

def transition (I : Ideal R) (n : Nat) :
    (R ⧸ I^(n+1)) →+* (R ⧸ I^n) :=
  Ideal.Quotient.factorPow I (Nat.le_succ n)

/-- The kernel of the actual transition is I^n/I^(n+1). -/
abbrev Layer (I : Ideal R) (n : Nat) := ↥(RingHom.ker (transition I n))

def powerToLayer (I : Ideal R) (n : Nat) : ↥(I^n) →+ Layer I n where
  toFun x := ⟨Ideal.Quotient.mk _ x.1,by
    change Ideal.Quotient.mk (I^n) x.1 = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr x.2⟩
  map_zero' := by apply Subtype.ext; exact map_zero (Ideal.Quotient.mk _)
  map_add' a b := by apply Subtype.ext; exact map_add (Ideal.Quotient.mk _) a.1 b.1

theorem powerToLayer_surjective (I : Ideal R) (n : Nat) :
    Function.Surjective (powerToLayer I n) := by
  intro z
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective z.1
  have hz : transition I n z.1 = 0 := z.2
  rw [← ha] at hz
  change Ideal.Quotient.mk (I^n) a = 0 at hz
  refine ⟨⟨a,Ideal.Quotient.eq_zero_iff_mem.mp hz⟩,?_⟩
  exact Subtype.ext ha

theorem powerToLayer_kernel (I : Ideal R) (n : Nat) (x : ↥(I^n)) :
    powerToLayer I n x = 0 ↔ x.1 ∈ I^(n+1) := by
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr h)

/-- Compatible finite-level ring equivalences restrict to additive
equivalences of the actual consecutive-power kernels. -/
def layerEquiv (I : Ideal R) (J : Ideal S)
    (e : ∀ n : Nat, (R ⧸ I^n) ≃+* (S ⧸ J^n))
    (he : CofinalFiltration.Compatible (CofinalFiltration.powers I)
      (CofinalFiltration.powers J) e) (n : Nat) :
    Layer I n ≃+ Layer J n where
  toFun x := ⟨e (n+1) x.1,by
    change transition J n (e (n+1) x.1) = 0
    have h : transition J n (e (n+1) x.1) = e n (transition I n x.1) :=
      he (Nat.le_succ n) x.1
    rw [h,show transition I n x.1 = 0 from x.2,map_zero]⟩
  invFun y := ⟨(e (n+1)).symm y.1,by
    change transition I n ((e (n+1)).symm y.1) = 0
    apply (e n).injective
    have h := he (Nat.le_succ n) ((e (n+1)).symm y.1)
    rw [RingEquiv.apply_symm_apply] at h
    change transition J n y.1 =
      e n (transition I n ((e (n+1)).symm y.1)) at h
    rw [← h,show transition J n y.1 = 0 from y.2,map_zero]⟩
  left_inv x := Subtype.ext ((e (n+1)).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((e (n+1)).apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add (e (n+1)) x.1 y.1)

def sameKernelEquiv {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) : B ≃+ C :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg))
end Layers

section Completion
variable {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S]

abbrev C := AdicCompletion (maximalIdeal R) R
abbrev extendedMax : Ideal (C (R:=R)) :=
  (maximalIdeal R).map (algebraMap R (C (R:=R)))

/-- Exact finite-level kernel for the Noetherian maximal-adic completion. -/
theorem completion_eval_kernel (n : Nat) :
    RingHom.ker (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom =
      (extendedMax (R:=R))^n := by
  let I := maximalIdeal R
  have hfg : I.FG := IsNoetherian.noetherian _
  have h := AdicCompletion.pow_smul_top_eq_ker_eval
    (I:=I) (M:=R) (n:=n) hfg
  rw [Ideal.smul_top_eq_map,Ideal.map_pow] at h
  ext x
  change AdicCompletion.evalₐ I n x = 0 ↔
    x ∈ ((I.map (algebraMap R (AdicCompletion I R)))^n)
  have hz : AdicCompletion.evalₐ I n x = 0 ↔
      AdicCompletion.eval I R n x = 0 := by
    constructor
    · intro hx
      rw [← AdicCompletion.factor_evalₐ_eq_eval I x
        (show I^n ≤ I^n • ⊤ by rw [smul_eq_mul,Ideal.mul_top]),hx,map_zero]
    · intro hx
      rw [← AdicCompletion.factor_eval_eq_evalₐ I x
        (show I^n • ⊤ ≤ I^n by rw [smul_eq_mul,Ideal.mul_top]),hx,map_zero]
  rw [hz]
  change x ∈ (AdicCompletion.eval I R n).ker ↔
    x ∈ (((I.map (algebraMap R (AdicCompletion I R)))^n).restrictScalars R)
  rw [h]

def completedFinite (n : Nat) :
    (C (R:=R) ⧸ (extendedMax (R:=R))^n) ≃+*
      (R ⧸ (maximalIdeal R)^n) :=
  (Ideal.quotEquivOfEq (completion_eval_kernel (R:=R) n).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (AdicCompletion.surjective_evalₐ (maximalIdeal R) n))

theorem completedFinite_mk (n : Nat) (x : C (R:=R)) :
    completedFinite (R:=R) n (Ideal.Quotient.mk _ x) =
      AdicCompletion.evalₐ (maximalIdeal R) n x := by
  simp [completedFinite]

theorem completedFinite_compatible :
    CofinalFiltration.Compatible (CofinalFiltration.powers (extendedMax (R:=R)))
      (CofinalFiltration.powers (maximalIdeal R)) (completedFinite (R:=R)) := by
  intro m n h z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.factorPow (maximalIdeal R) h
    (completedFinite (R:=R) n (Ideal.Quotient.mk _ a)) =
      completedFinite (R:=R) m (Ideal.Quotient.mk _ a)
  rw [completedFinite_mk,completedFinite_mk]
  exact CofinalFiltration.eval_transition (maximalIdeal R) h a

theorem extendedMax_eq_maximal [IsLocalRing (C (R:=R))] :
    extendedMax (R:=R) = maximalIdeal (C (R:=R)) := by
  have h := completion_eval_kernel (R:=R) 1
  letI : ((maximalIdeal R)^1).IsMaximal := by simpa using
    (IsLocalRing.maximalIdeal.isMaximal R)
  letI : Field (R ⧸ (maximalIdeal R)^1) := Ideal.Quotient.field _
  rw [pow_one] at h
  rw [← h]
  exact IsLocalRing.ker_eq_maximalIdeal _
    (AdicCompletion.surjective_evalₐ (maximalIdeal R) 1)

/-- All layers of the original local ring are those of its complete
local model. In particular, the layer index does not change under
completion. -/
def originalLayerEquiv (e : C (R:=R) ≃+* S) (n : Nat) :
    Layer (maximalIdeal R) n ≃+ Layer (maximalIdeal S) n := by
  letI : IsLocalRing (C (R:=R)) := e.symm.isLocalRing
  have hm : (extendedMax (R:=R)).map e.toRingHom = maximalIdeal S := by
    rw [extendedMax_eq_maximal]
    exact IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective
  exact (layerEquiv _ _ (completedFinite (R:=R))
    (completedFinite_compatible (R:=R)) n).symm.trans
      (layerEquiv _ _ (CofinalFiltration.powerEquivOfRingEquiv e _ _ hm)
        (CofinalFiltration.powerEquivOfRingEquiv_compatible e _ _ hm) n)
end Completion

section Models
open Brent.Formal.PublicationHilbert
variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

def fieldLayerEquiv (n : Nat) :
    Layer (mX σ k) n ≃+ (Exponents σ n → k) :=
  sameKernelEquiv (powerToLayer (mX σ k) n)
    (fieldLeading (σ:=σ) (k:=k) n).toAddMonoidHom
    (powerToLayer_surjective _ _) (fieldLeading_surjective n) (by
      ext x
      exact (powerToLayer_kernel _ _ x).trans (fieldLeading_kernel n x).symm)

def fieldModelLayerEquiv (n : Nat) :
    Layer (maximalIdeal (MvPowerSeries σ k)) n ≃+ (Exponents σ n → k) := by
  rw [FieldLocalCompletion.series_maximal_eq_variables]
  exact fieldLayerEquiv n

def mixedLayerEquiv {A : Type*} [CommRing A] [IsDomain A]
    (c : A) (hc : c ≠ 0) (rho : A →+* k)
    (hr : RingHom.ker rho = Ideal.span {c}) (hs : Function.Surjective rho)
    (n : Nat) :
    Layer (mixedIdeal (σ:=σ) c) n ≃+ (BoundedExponents σ n → k) :=
  sameKernelEquiv (powerToLayer (mixedIdeal (σ:=σ) c) n)
    (mixedLeading c hc rho n)
    (powerToLayer_surjective _ _) (mixedLeading_surjective c hc rho hs n) (by
      ext x
      exact (powerToLayer_kernel _ _ x).trans
        (mixedLeading_kernel c hc rho hr n x).symm)
end Models

open Brent.Formal.PublicationHilbert
open Brent.Paper2.IntegralLocalCompletion (OriginalMarkedLocalRing)

abbrev RationalLocal := PointLocalRing (dps48 Rat) dps48_rat_solves
abbrev SpecialLocal := PointLocalRing FieldModelGeometry.special FieldModelGeometry.special_solves

/-- The degree-n piece of the ORIGINAL rational local ring. -/
def rationalLayer (n : Nat) :
    Layer (maximalIdeal RationalLocal) n ≃+
      (Exponents (Fin 151) n → Rat) := by
  let e := Classical.choice FieldLocalCompletion.originalRationalCompletion
  exact (originalLayerEquiv e n).trans (fieldModelLayerEquiv n)

/-- Additivity over Q implies Q-linearity. Thus the actual rational
degree quotient has the indicated finite dimension. -/
theorem rational_hilbert_actual (n : Nat) :
    Module.finrank Rat
      ((RingHom.ker (transition (maximalIdeal RationalLocal) n)).restrictScalars Rat) =
        Nat.choose (150+n) n := by
  let e : ((RingHom.ker (transition (maximalIdeal RationalLocal) n)).restrictScalars Rat)
      ≃ₗ[Rat] (Exponents (Fin 151) n → Rat) :=
    { rationalLayer n with map_smul' := fun a x => map_rat_smul (rationalLayer n) a x }
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card,card_exponents,Fintype.card_fin]
  congr 1
  omega

def specialLayer (n : Nat) :
    Layer (maximalIdeal SpecialLocal) n ≃+
      (Exponents (Fin 151) n → ZMod 3) := by
  let e := Classical.choice FieldLocalCompletion.originalSpecialCompletion
  exact (originalLayerEquiv e n).trans (fieldModelLayerEquiv n)

theorem special_hilbert_actual (n : Nat) :
    Module.finrank (ZMod 3)
      ((RingHom.ker (transition (maximalIdeal SpecialLocal) n)).restrictScalars (ZMod 3)) =
        Nat.choose (150+n) n := by
  let e : ((RingHom.ker (transition (maximalIdeal SpecialLocal) n)).restrictScalars (ZMod 3))
      ≃ₗ[ZMod 3] (Exponents (Fin 151) n → ZMod 3) :=
    { specialLayer n with map_smul' := fun a x => ZMod.map_smul (specialLayer n) a x }
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card,card_exponents,Fintype.card_fin]
  congr 1
  omega

def integralLayer (n : Nat) :
    Layer (maximalIdeal OriginalMarkedLocalRing) n ≃+
      (BoundedExponents (Fin 151) n → ZMod 3) := by
  let e := Classical.choice IntegralLocalCompletion.originalMarkedLocalCompletion
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc : (3 : PadicInt 3) ≠ 0 := by norm_num
  have hr : RingHom.ker (PadicInt.toZMod (p:=3)) =
      Ideal.span {(3 : PadicInt 3)} := by
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p]
  have hs : Function.Surjective (PadicInt.toZMod (p:=3)) := by
    intro a
    refine ⟨(a.val : PadicInt 3),?_⟩
    rw [map_natCast,ZMod.natCast_zmod_val]
  have hm : maximalIdeal (MvPowerSeries (Fin 151) (PadicInt 3)) =
      mixedIdeal (σ:=Fin 151) (3 : PadicInt 3) :=
    MixedAdicCompleteness.maximalIdeal_eq _ PadicInt.maximalIdeal_eq_span_p
  exact (originalLayerEquiv e n).trans (by
    rw [hm]
    exact mixedLayerEquiv _ hc _ hr hs n)

/-- Exact cardinality of every integral degree quotient. As a residue
F3 vector space, this is the Hilbert coefficient choose(151+n,n).
The additional grading direction is the uniformizer, not a variable
in the 151-variable formal chart. -/
theorem integral_hilbert_actual_card (n : Nat) :
    Nat.card (Layer (maximalIdeal OriginalMarkedLocalRing) n) =
      3^(Nat.choose (151+n) n) := by
  rw [Nat.card_congr (integralLayer n).toEquiv,Nat.card_eq_fintype_card,
    Fintype.card_fun,card_bounded,Fintype.card_fin,ZMod.card]


/-- The integral layer is killed by 3. Its F3-module structure is the
canonical one on a 3-torsion additive group, not an arbitrary scalar
action chosen to force a dimension count. -/
theorem integralLayer_three_nsmul (n : Nat)
    (x : Layer (maximalIdeal OriginalMarkedLocalRing) n) : 3 • x = 0 := by
  apply (integralLayer n).injective
  rw [map_nsmul,map_zero]
  funext d
  change 3 • (integralLayer n x d) = 0
  rw [← Nat.cast_smul_eq_nsmul (R:=ZMod 3)]
  norm_num

local instance integralLayerModule (n : Nat) :
    Module (ZMod 3) (Layer (maximalIdeal OriginalMarkedLocalRing) n) :=
  AddCommGroup.zmodModule (integralLayer_three_nsmul n)

/-- The actual integral Hilbert function in every degree. -/
theorem integral_hilbert_actual (n : Nat) :
    Module.finrank (ZMod 3) (Layer (maximalIdeal OriginalMarkedLocalRing) n) =
      Nat.choose (151+n) n := by
  let e : Layer (maximalIdeal OriginalMarkedLocalRing) n
      ≃ₗ[ZMod 3] (BoundedExponents (Fin 151) n → ZMod 3) :=
    { integralLayer n with map_smul' := fun a x => ZMod.map_smul (integralLayer n) a x }
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card,card_bounded,Fintype.card_fin]

end
end Brent.Paper2.PublicationHilbert
