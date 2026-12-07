import Brent.Paper2.CoreData.Section

/-! The explicit raw five-base marked core, with denominators cleared
only by units at its mark. The target here is the tensor of the
archived section. Its independent identification with the prescribed
moving ambient tensor is a separate obligation, not assumed proved. -/
namespace Brent.Paper2.ActualCore
open Core
open scoped BigOperators

noncomputable def termNum (e : CoreEquation) (s : CoreTerm) : P :=
  num (s,.u,e.1)*num (s,.v,e.2.1)*num (s,.w,e.2.2)

noncomputable def termDen (e : CoreEquation) (s : CoreTerm) : P :=
  den (s,.u,e.1)*den (s,.v,e.2.1)*den (s,.w,e.2.2)

noncomputable def targetDen (e : CoreEquation) : P :=
  ∏ s, termDen e s

noncomputable def targetNum (e : CoreEquation) : P :=
  ∑ s : CoreTerm, termNum e s *
    ∏ t ∈ Finset.univ.erase s, termDen e t

abbrev markBase : Core.Base → Rat := fun _ => 1

theorem termDen_unit (e : CoreEquation) (s : CoreTerm) :
    MvPolynomial.eval markBase (termDen e s) ≠ 0 := by
  simp only [termDen,map_mul]
  exact mul_ne_zero (mul_ne_zero (den_at_mark _) (den_at_mark _)) (den_at_mark _)

theorem targetDen_unit (e : CoreEquation) :
    MvPolynomial.eval markBase (targetDen e) ≠ 0 := by
  rw [targetDen,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun s _ => termDen_unit e s)

/-- Actual data for the raw chart. Its ambient equivalence must still
be derived from the six-line source and sixth-line transport. -/
noncomputable def data : CoreData where
  anchors := anchor
  anchors_inj := anchor_injective
  anchorValue := markFactor ∘ anchor
  numerator := targetNum
  denominator := targetDen
  baseMark := markBase
  factorMark := markFactor
  anchors_marked := fun _ => rfl
  denom_unit := targetDen_unit

/-- Clearing denominators is valid even in a nonreduced ring when
the entries satisfy their multiplicative fraction equations. -/
theorem cleared_sum {R : Type*} [CommRing R]
    (n d v : CoreTerm → R) (h : ∀ s, n s=d s*v s) :
    (∑ s : CoreTerm, n s*∏ t ∈ Finset.univ.erase s, d t) =
      (∏ t, d t)*(∑ s, v s) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [h s]
  have hp : (∏ t ∈ Finset.univ.erase s, d t)*d s =
      ∏ t, d t := Finset.prod_erase_mul _ _ (Finset.mem_univ s)
  rw [← hp]
  ring

theorem eval_targetNum (e : CoreEquation) :
    MvPolynomial.eval markBase (targetNum e) =
      MvPolynomial.eval markBase (targetDen e) *
      ∑ s : CoreTerm, markFactor (s,.u,e.1) *
        markFactor (s,.v,e.2.1)*markFactor (s,.w,e.2.2) := by
  simp only [targetNum,targetDen,map_sum,map_mul,map_prod]
  apply cleared_sum
  intro s
  simp only [termNum,termDen,map_mul]
  rw [eval_num,eval_num,eval_num]
  ring

theorem eval_core_factor (d : CoreData) (x : FactorSlot) :
    MvPolynomial.eval (Core.marked d) (Core.factor d x) =
      d.factorMark x := by
  classical
  by_cases hx : x ∈ Set.range d.anchors
  · simp only [Core.factor,dif_pos hx,MvPolynomial.eval_C]
    rw [← d.anchors_marked (Classical.choose hx),Classical.choose_spec hx]
  · simp [Core.factor,hx,Core.marked]

theorem eval_liftBase (d : CoreData) (p : MvPolynomial Core.Base Rat) :
    MvPolynomial.eval (Core.marked d) (Core.liftBase d p) =
      MvPolynomial.eval d.baseMark p := by
  have h : (MvPolynomial.eval (Core.marked d)).comp (Core.liftBase d) =
      MvPolynomial.eval d.baseMark := by
    ext i <;> simp [Core.liftBase,Core.marked]
  exact DFunLike.congr_fun h p

/-- The concrete section mark solves all 512 cleared equations.
This follows uniformly from the fraction identity, rather than
512 separate expensive reductions. -/
theorem mark_solves (e : CoreEquation) :
    MvPolynomial.eval (Core.marked data) (Core.residual data e)=0 := by
  simp only [Core.residual,map_sub,map_mul,map_sum,eval_liftBase,eval_core_factor]
  change MvPolynomial.eval markBase (targetDen e) *
      (∑ s : CoreTerm, markFactor (s,.u,e.1) *
        markFactor (s,.v,e.2.1)*markFactor (s,.w,e.2.2)) -
      MvPolynomial.eval markBase (targetNum e)=0
  rw [eval_targetNum,sub_self]

noncomputable abbrev MarkedRing := Core.LocalRing data mark_solves

end Brent.Paper2.ActualCore
