import Brent.Paper2.Data.Base
import Brent.Paper2.PrimeImages

/-! Definitions for the actual normalized core and aggregate chart.
The concrete coefficient tables must be imported from the pinned
ambient and relative archives before instantiating CoreData.
In particular no instance of CoreData with an unrelated tensor can
establish a theorem about the ordered DPS48 point. -/
namespace Brent.Paper2.Core

abbrev Base := Fin 5
abbrev CoreTerm := Fin 16
abbrev Entry := Fin 8
abbrev CoreEquation := Entry × Entry × Entry
abbrev FactorSlot := CoreTerm × Mode × Entry
abbrev AnchorSlot := CoreTerm × Fin 2

/-- Two prescribed coordinates per term; the map is injective on all
32 anchors. Denominators of the five-base target must be marked units. -/
structure CoreData where
  anchors : AnchorSlot → FactorSlot
  anchors_inj : Function.Injective anchors
  anchorValue : AnchorSlot → Rat
  numerator : CoreEquation → MvPolynomial Base Rat
  denominator : CoreEquation → MvPolynomial Base Rat
  baseMark : Base → Rat
  factorMark : FactorSlot → Rat
  anchors_marked : ∀ a, factorMark (anchors a) = anchorValue a
  denom_unit : ∀ e, MvPolynomial.eval baseMark (denominator e) ≠ 0

abbrev FreeFactor (d : CoreData) := {x : FactorSlot // x ∉ Set.range d.anchors}
abbrev Vars (d : CoreData) := Base ⊕ FreeFactor d

noncomputable def marked (d : CoreData) : Vars d → Rat
  | .inl i => d.baseMark i
  | .inr x => d.factorMark x.val

noncomputable def factor (d : CoreData) (x : FactorSlot) : MvPolynomial (Vars d) Rat := by
  classical
  exact if h : x ∈ Set.range d.anchors then
    MvPolynomial.C (d.anchorValue (Classical.choose h))
  else MvPolynomial.X (.inr ⟨x,h⟩)

noncomputable def liftBase (d : CoreData) : MvPolynomial Base Rat →+* MvPolynomial (Vars d) Rat :=
  (MvPolynomial.rename (Sum.inl : Base → Vars d)).toRingHom

noncomputable def residual (d : CoreData) (e : CoreEquation) : MvPolynomial (Vars d) Rat :=
  liftBase d (d.denominator e) *
      (∑ s : CoreTerm, factor d (s,.u,e.1) * factor d (s,.v,e.2.1) *
        factor d (s,.w,e.2.2)) - liftBase d (d.numerator e)

noncomputable def coreIdeal (d : CoreData) : Ideal (MvPolynomial (Vars d) Rat) :=
  Ideal.span (Set.range (residual d))

abbrev RingAtChart (d : CoreData) := MvPolynomial (Vars d) Rat ⧸ coreIdeal d

noncomputable def evalAtMark (d : CoreData)
    (hs : ∀ e, MvPolynomial.eval (marked d) (residual d e) = 0) :
    RingAtChart d →+* Rat :=
  Ideal.Quotient.lift _ (MvPolynomial.eval (marked d)) <| by
    have hle : coreIdeal d ≤ RingHom.ker (MvPolynomial.eval (marked d)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact hs e
    exact fun _ hx => hle hx

theorem evalAtMark_surjective (d : CoreData) (hs) :
    Function.Surjective (evalAtMark d hs) := by
  intro a
  exact ⟨Ideal.Quotient.mk _ (MvPolynomial.C a),MvPolynomial.eval_C a⟩

noncomputable abbrev LocalRing (d : CoreData) (hs) :=
  letI : (RingHom.ker (evalAtMark d hs)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (evalAtMark_surjective d hs)
  Localization.AtPrime (RingHom.ker (evalAtMark d hs))

set_option maxHeartbeats 2000000 in
/-- Dimension arithmetic in the marked local ring, with genuine prime
chains as witnesses. This is not a claim that the actual data are loaded. -/
theorem dimension_nine (d : CoreData) (hs)
    (P : PrimeSpectrum (LocalRing d hs))
    (c : LTSeries (PrimeSpectrum (LocalRing d hs)))
    (hP : P < c.head) (hLen : c.length = 8)
    (hupper : ringKrullDim (LocalRing d hs) ≤ 9) :
    ringKrullDim (LocalRing d hs) = 9 := by
  apply le_antisymm hupper
  have h := Order.LTSeries.length_le_krullDim (c.cons P hP)
  rw [RelSeries.cons_length,hLen] at h
  exact h

end Brent.Paper2.Core
