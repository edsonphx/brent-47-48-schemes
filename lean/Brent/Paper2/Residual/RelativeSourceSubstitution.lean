import Brent.Paper2.Residual.RelativeCenteredPair

/-!
The all-orders substitution into the actual 182-coordinate chart.
There are precisely six independent reference coordinates and
176 centered spectral coordinates. No spectral coefficient or
total equation is supplied as an independent formal parameter.

This interface is deliberately independent of RelativeDivisor,
which lives on the residual-closure development contributor's branch. After merging,
its three equations and the free-unit test directly construct
RelativeDivisor.CompatibleSource.
-/
namespace Brent.Paper2.Residual.RelativeSourceSubstitution

open MvPowerSeries Brent.Formal
open RelativeAugmentedChart (Free Aug Vars PS)
open RelativeCenteredPair
open Nonlinear RegularAt
open Spectral.TransferJacobian (row col)

abbrev Source := MvPowerSeries Free Rat
abbrev K := FractionRing Source

noncomputable def ctx : Context Source K where
  emb := algebraMap Source K
  mark := constantCoeff
  inj := IsFractionRing.injective Source K
  unit := fun x hx => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)

noncomputable def baseIn (i : Fin 6) : Source := X (Sum.inl i)
theorem baseIn_zero (i : Fin 6) : constantCoeff (baseIn i)=0 := constantCoeff_X _

noncomputable def baseMap : RelativeTarget.BaseRing →+* Source :=
  (substAlgHom (hasSubst_of_constantCoeff_zero baseIn_zero)).toRingHom

noncomputable def pairCoord (P : RegularPair ctx) : Fin 176 → Source :=
  centered ctx P C

theorem pairCoord_zero (P : RegularPair ctx) (i : Fin 176) :
    constantCoeff (pairCoord P i)=0 :=
  centered_mark ctx P C (by ext q; simp [ctx]) i

/-- Every variable in the augmented chart has an explicit source
value. The last three physical coefficients, indices 173..175,
are precisely the three vertical free coordinates. -/
noncomputable def a (P : RegularPair ctx) : Vars → Source
  | Sum.inl (Sum.inl i) => baseIn i
  | Sum.inl (Sum.inr j) => pairCoord P ⟨173+j.val,by omega⟩
  | Sum.inr j => pairCoord P ⟨j.val,by omega⟩

theorem a_centered (P : RegularPair ctx) (i : Vars) :
    constantCoeff (a P i)=0 := by
  rcases i with (i|i)|i
  · exact baseIn_zero i
  · exact pairCoord_zero P _
  · exact pairCoord_zero P _

noncomputable def hom (P : RegularPair ctx) : PS →+* Source :=
  (substAlgHom (hasSubst_of_constantCoeff_zero (a_centered P))).toRingHom

theorem hom_X (P : RegularPair ctx) (i : Vars) :
    hom P (X i)=a P i :=
  substAlgHom_X (hasSubst_of_constantCoeff_zero (a_centered P)) i

theorem hom_C (P : RegularPair ctx) :
    (hom P).comp (C : Rat →+* PS)=(C : Rat →+* Source) := by
  ext q
  exact (substAlgHom (hasSubst_of_constantCoeff_zero (a_centered P))).commutes q

theorem a_pairVar (P : RegularPair ctx) (i : Fin 176) :
    a P (RelativeAugmentedChart.pairVar i)=pairCoord P i := by
  unfold RelativeAugmentedChart.pairVar
  split
  · rfl
  · change pairCoord P _=pairCoord P i
    congr 1
    apply Fin.ext
    simp
    omega

theorem hom_x (P : RegularPair ctx) :
    hom P ∘ RelativeAugmentedChart.x=pairCoord P := by
  funext i
  rw [Function.comp_apply,RelativeAugmentedChart.x,hom_X,a_pairVar]

theorem hom_baseIn (P : RegularPair ctx) (i : Fin 6) :
    hom P (RelativeTarget.baseIn i)=baseIn i := by
  rw [RelativeTarget.baseIn,hom_X]
  rfl

/-- Reference total uses the same six formal variables, not a
second independently varied graph point. -/
theorem hom_target (P : RegularPair ctx) (i : Fin 256) :
    hom P (RelativeTarget.target i)=baseMap (RelativeTarget.packed i) := by
  change subst (a P) (subst RelativeTarget.baseIn (RelativeTarget.packed i))=_
  rw [subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero RelativeTarget.baseIn_zero)
    (hasSubst_of_constantCoeff_zero (a_centered P))]
  have he : (fun j : Fin 6 => subst (a P) (RelativeTarget.baseIn j))=baseIn :=
    funext (hom_baseIn P)
  rw [he]
  rfl

theorem hom_pair (P : RegularPair ctx) (g : Fin 2) (k : Fin 8) :
    (RelativePairChart.pair C RelativeAugmentedChart.x g k).map (hom P)=
      RelativePairChart.pair C (pairCoord P) g k := by
  rw [RelativePairChart.map_pair,hom_C,hom_x]

theorem hom_total (P : RegularPair ctx) (i : Fin 256) :
    hom P (RelativeAugmentedChart.total i)=
      RelativePairChart.packedTotal C (pairCoord P) i := by
  rw [RelativeAugmentedChart.total,RelativePairChart.map_total,hom_C,hom_x]

theorem hom_minor (P : RegularPair ctx) :
    hom P RelativeAugmentedChart.h=
      RelativeAugmentedChart.receiverMinor C (pairCoord P) := by
  rw [RelativeAugmentedChart.h,RelativeAugmentedChart.map_minor,hom_C,hom_x]

theorem pair_physical (P : RegularPair ctx) (g : Fin 2) (k : Fin 8) :
    ((RelativePairChart.pair C RelativeAugmentedChart.x g k).map (hom P)).map ctx.emb=
      P.T g k := by
  rw [hom_pair]
  exact chart_pair_emb ctx P C g k

/-- All formal total equations follow from actual physical
equality with the embedded reference target. The hypothesis is
an equality of original physical entries, not of chart coordinates. -/
theorem totals (P : RegularPair ctx)
    (hT : ∀ i : Fin 256,
      let k := Fin.ofNat 8 (i.val/32)
      let j := Fin.ofNat 32 i.val
      (P.T 0 k+P.T 1 k) (row j) (col (RationalAnchor.parity k) j)=
        ctx.emb (baseMap (RelativeTarget.packed i))) (i : Fin 256) :
    subst (a P) (RelativeAugmentedChart.total i-RelativeTarget.target i)=0 := by
  change hom P (RelativeAugmentedChart.total i-RelativeTarget.target i)=0
  rw [map_sub,hom_total,hom_target]
  apply sub_eq_zero.mpr
  apply ctx.inj
  rw [show pairCoord P=centered ctx P C from rfl,chart_total_emb ctx P C]
  exact hT i

theorem rankFour (P : RegularPair ctx)
    (h : Geometry.ActualReceiverMinor.minor (RelativeTransport.full (P.T 0))=0) :
    subst (a P) RelativeAugmentedChart.h=0 := by
  change hom P RelativeAugmentedChart.h=0
  rw [hom_minor]
  exact chart_minor_zero ctx P C h

/-- The exact remaining integration interface: actual physical
commutation is in P; equality of total and rank-four receiver are
physical statements; the only extra geometric datum is the free
differential. This records precisely the constructor inputs of
RelativeDivisor.CompatibleSource, without importing that branch. -/
theorem source_equations (P : RegularPair ctx)
    (hT : ∀ i : Fin 256,
      let k := Fin.ofNat 8 (i.val/32)
      let j := Fin.ofNat 32 i.val
      (P.T 0 k+P.T 1 k) (row j) (col (RationalAnchor.parity k) j)=
        ctx.emb (baseMap (RelativeTarget.packed i)))
    (hR : Geometry.ActualReceiverMinor.minor (RelativeTransport.full (P.T 0))=0) :
    (∀ i,constantCoeff (a P i)=0) ∧
    (∀ i : Fin 256,subst (a P) (RelativeAugmentedChart.total i-RelativeTarget.target i)=0) ∧
    subst (a P) RelativeAugmentedChart.h=0 :=
  ⟨a_centered P,totals P hT,rankFour P hR⟩

end Brent.Paper2.Residual.RelativeSourceSubstitution
