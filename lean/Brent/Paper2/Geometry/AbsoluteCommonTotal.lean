import Brent.Paper2.Geometry.AbsoluteRawTotal
import Brent.Paper2.Geometry.AbsoluteCoreRecovery

/-! The actual absolute common-total equation in the prime image
quotient. The original archived factor identities are multiplicative
equations, so their denominators are cleared by ActualCore.cleared_sum
without any extra assumption about the section fractions.
The sole upstream premise is actual receiving compatibility. -/
namespace Brent.Paper2.Geometry.AbsoluteCommonTotal
open scoped BigOperators
open Nonlinear Residual
open RelativeTransport RelativeFrame
open AbsoluteRawDescent AbsoluteRawTotal
open AbsoluteTransverseImage
open OriginalFrames
noncomputable section

local notation "b" => referenceBase
local notation "v" => graphModuli b.A b.T b.s b.r b.c

theorem moduli_open : OriginalFrames.UnitOpen v := by
  have u := AbsoluteTotalRegular.gauge_open
  constructor
  · simp [graphModuli,u.A,u.A1]
  · change 2*b.A/(b.A+1)-2≠0
    have h : 2*b.A/(b.A+1)-2= -2/(b.A+1) := by
      field_simp [u.A1] <;> ring
    rw [h]
    simp [u.A1]
  · change b.A*(1+b.r*b.s)/(b.A+1)≠0
    have hrs : 1+b.r*b.s≠0 := by simpa [mul_comm] using u.sr1
    exact div_ne_zero (mul_ne_zero u.A hrs) u.A1
  · exact u.c
  · exact u.r
  · simp [graphModuli,u.A,u.T,u.s,u.r,u.A1]
  · rw [OriginalTotal.graph_d _ _ _ _ _ u]
    simp [u.A,u.r,u.s,u.A1]
  · rw [OriginalTotal.graph_e _ _ _ _ _ u]
    have hrs : b.r+b.s≠0 := by simpa [add_comm] using u.sr
    simp [u.A,u.r,hrs,u.A1]
  · rw [OriginalTotal.graph_n _ _ _ _ _ u]
    simp [u.A,u.r,u.s,u.k,u.A1]

theorem section_base : sectionBase v=Cbase := by
  have u := AbsoluteTotalRegular.gauge_open
  exact section_base_binding b.A b.T b.s b.r b.c (by norm_num)
    u.A u.A1 u.r u.s (by simpa [add_comm] using u.sr)
    (by simpa [mul_comm] using u.sr1)

def ev : MvPolynomial Core.Base Rat →+* K :=
  MvPolynomial.eval₂Hom (algebraMap Rat K) Cbase

theorem ev_section : ev=sectionEval v := by
  unfold ev sectionEval
  rw [section_base]

/-- Reindex the existing sixteen ordered factors by the raw labels
from the archive. No new spectral recovery is introduced. -/
def modeFin : Brent.Mode → Fin 3
  | .u => 0
  | .v => 1
  | .w => 2

theorem mode_roundtrip (m : Brent.Mode) : OriginalFrames.mode (modeFin m)=m := by
  cases m <;> rfl

def ordered (x : Core.FactorSlot) : K :=
  let p := AbsoluteAggregates.labelEquiv.symm x.1
  orderedFactor v p.1 p.2 (modeFin x.2.1) x.2.2

theorem ordered_at_slot (g : Fin 2) (s : Fin 8) (m : Fin 3) (i : Fin 8) :
    ordered (AbsoluteAggregates.slot g s (OriginalFrames.mode m) i)=
      orderedFactor v g s m i := by
  have hp : AbsoluteAggregates.labelEquiv.symm
      (MarkedSpectral.orderedLabel g s)=(g,s) :=
    AbsoluteAggregates.labelEquiv.symm_apply_apply (g,s)
  unfold ordered AbsoluteAggregates.slot
  simp only [hp]
  fin_cases m <;> rfl

theorem ordered_fraction (x : Core.FactorSlot) :
    ordered x*ev (ActualCore.den x)=ev (ActualCore.num x) := by
  rcases x with ⟨l,m,i⟩
  let p := AbsoluteAggregates.labelEquiv.symm l
  have hp : MarkedSpectral.orderedLabel p.1 p.2=l :=
    AbsoluteAggregates.labelEquiv.apply_symm_apply l
  have hx : OriginalFrames.slot p.1 p.2 (modeFin m) i=(l,m,i) := by
    unfold OriginalFrames.slot
    rw [AbsoluteRawDescent.label_binding,mode_roundtrip,hp]
  rw [ev_section]
  have h := OriginalFrames.binding v moduli_open p.1 p.2 (modeFin m) i
  rw [hx] at h
  exact h

/-- Exact all-entry common total after graph descent and the three
raw mode frames. The right side is indexed by the original sixteen
section labels, not by a newly chosen rank decomposition. -/
theorem entries_total (hr : ActualPhysicalClosure.ReceivingCompatible)
    (e : Core.CoreEquation) :
    Centries (0,e)+Centries (1,e)=
      ∑ s : Fin 16,ordered (s,.u,e.1)*ordered (s,.v,e.2.1)*ordered (s,.w,e.2.2) := by
  have h := congrArg (fun T : Full (R:=K) => T e.1 (pairCol (e.2.1,e.2.2)))
    (raw_add b.A b.T b.s b.r b.c (Cphysical 0) (Cphysical 1))
  have he := raw_total_entry b AbsoluteTotalRegular.gauge_open e.1 e.2.1 e.2.2
  rw [AbsoluteTotalRegular.physical_total hr] at h
  change raw b.A b.T b.s b.r b.c (stack (upperTensor b) (lowerTensor b))
      e.1 (pairCol (e.2.1,e.2.2))=Centries (0,e)+Centries (1,e) at h
  rw [← h,he,← AbsoluteAggregates.total_eq ordered e]
  simp only [AbsoluteAggregates.aggregate,← show OriginalFrames.mode (0:Fin 3)=Brent.Mode.u from rfl,
    ← show OriginalFrames.mode (1:Fin 3)=Brent.Mode.v from rfl,
    ← show OriginalFrames.mode (2:Fin 3)=Brent.Mode.w from rfl,
    ordered_at_slot,Fin.sum_univ_two]

/-- The cleared original section equation is established in the
actual fraction field, for each of the 512 raw core coordinates. -/
theorem cleared_field (hr : ActualPhysicalClosure.ReceivingCompatible)
    (e : Core.CoreEquation) :
    ev (ActualCore.data.denominator e)*(Centries (0,e)+Centries (1,e))=
      ev (ActualCore.data.numerator e) := by
  rw [entries_total hr e]
  change ev (ActualCore.targetDen e)*
    (∑ s : Fin 16,ordered (s,.u,e.1)*ordered (s,.v,e.2.1)*ordered (s,.w,e.2.2))=
      ev (ActualCore.targetNum e)
  simp only [ActualCore.targetDen,ActualCore.targetNum,map_prod,map_sum,map_mul]
  symm
  apply ActualCore.cleared_sum
  intro s
  simp only [ActualCore.termNum,ActualCore.termDen,map_mul]
  rw [← ordered_fraction (s,.u,e.1),← ordered_fraction (s,.v,e.2.1),
    ← ordered_fraction (s,.w,e.2.2)]
  ring

open AbsoluteMarkedSpectra (A entry)
open AbsolutePencilCommutation (intoField intoField_injective entry_field)

theorem base_field (i : Core.Base) :
    intoField (AbsoluteCoreRecovery.base i)=Cbase i := by
  simp [AbsoluteCoreRecovery.base,AbsoluteCoreRecovery.q,intoField,Cmap,
    AbsoluteAggregates.evaluation,AbsoluteAggregates.outputs]

theorem eval_field (p : MvPolynomial Core.Base Rat) :
    intoField (MvPolynomial.eval₂Hom (algebraMap Rat A)
      AbsoluteCoreRecovery.base p)=ev p := by
  have h : intoField.comp (MvPolynomial.eval₂Hom (algebraMap Rat A)
      AbsoluteCoreRecovery.base)=ev := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,ev]
      change Cmap (MvPolynomial.C r)=_
      simp
    · intro i
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X,ev]
      exact base_field i
  exact DFunLike.congr_fun h p

/-- Discharges the precise TotalIdentity used by the marked-core
pullback. There is no additional source, spectral, total or rank
hypothesis. Injectivity is that of the actual prime image quotient. -/
theorem totalIdentity (hr : ActualPhysicalClosure.ReceivingCompatible) :
    AbsoluteCoreRecovery.TotalIdentity := by
  intro e
  apply intoField_injective
  rw [map_mul,map_add,eval_field,eval_field,entry_field,entry_field]
  exact cleared_field hr e

/-- Nine-dimensional lower bound in the original five-base marked
core, with receiving compatibility as its only upstream premise. -/
theorem marked_core_lower (hr : ActualPhysicalClosure.ReceivingCompatible) :
    (9 : WithBot ℕ∞) ≤ ringKrullDim ActualCore.MarkedRing :=
  AbsoluteCoreRecovery.core_dimension_of_total hr (totalIdentity hr)

end
end Brent.Paper2.Geometry.AbsoluteCommonTotal

namespace Brent.Paper2.Geometry.AbsoluteCoreRecovery

/-- The common-total identity for the actual absolute image, not
an independent input to the core recovery. -/
theorem actual_totalIdentity
    (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    TotalIdentity :=
  AbsoluteCommonTotal.totalIdentity hr

theorem core_dimension_of_receiving
    (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    (9 : WithBot ℕ∞) ≤ ringKrullDim ActualCore.MarkedRing :=
  core_dimension_of_total hr (actual_totalIdentity hr)

end Brent.Paper2.Geometry.AbsoluteCoreRecovery
