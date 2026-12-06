import Brent.Paper2.Early.RationalFamilies.LwhData
import Brent.Paper2.Early.RationalFamilies.Chart1Data
import Brent.Paper2.Early.RationalFamilies.Chart2Data
import Brent.Paper2.Early.RationalFamilies.Chart3Data
import Brent.Paper2.Early.RationalFamilies.Chart4Data

/-! Item 22: six exact counterexamples to additive superposition at the
D(2) mark, in the original ordered factors and at chart parameters (1,1).
A single nonzero Brent coordinate suffices for each pair. The witness
values are checked against the original family definitions, rather than
against a copied residual table. No external arithmetic is trusted. -/
namespace Brent.Paper2.RestrictedTangents.Superposition
open Brent Brent.Paper2.Early.RationalFamilies

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev P : Decomposition Rat (Fin 4) (Fin 48) := point Lwh.family (2 : Rat)

def mixed (f g : Family) : Decomposition Rat (Fin 4) (Fin 48) where
  u s a := (point f (1 : Rat)).u s a + (point g (1 : Rat)).u s a - P.u s a
  v s a := (point f (1 : Rat)).v s a + (point g (1 : Rat)).v s a - P.v s a
  w s a := (point f (1 : Rat)).w s a + (point g (1 : Rat)).w s a - P.w s a

def residual (f g : Family) (a b c : Entry) : Rat :=
  (mixed f g).entry a b c - matrixMultiplicationEntry Rat a b c

theorem denominator_base : eval (2 : Rat) Lwh.family.den ≠ 0 := by
  decide +kernel

theorem denominator_1 : eval (1 : Rat) Chart1.family.den ≠ 0 := by
  decide +kernel

theorem denominator_2 : eval (1 : Rat) Chart2.family.den ≠ 0 := by
  decide +kernel

theorem denominator_3 : eval (1 : Rat) Chart3.family.den ≠ 0 := by
  decide +kernel

theorem denominator_4 : eval (1 : Rat) Chart4.family.den ≠ 0 := by
  decide +kernel

theorem residual_12 :
    residual Chart1.family Chart2.family (0, 0) (0, 0) (0, 0) =
      (192 : Rat) / 1057 := by
  decide +kernel

theorem fails_12 : ¬ (mixed Chart1.family Chart2.family).Solves := by
  intro h
  have hz : residual Chart1.family Chart2.family (0, 0) (0, 0) (0, 0) = 0 :=
    sub_eq_zero.mpr (h (0, 0) (0, 0) (0, 0))
  rw [residual_12] at hz
  norm_num at hz

theorem residual_13 :
    residual Chart1.family Chart3.family (0, 0) (0, 0) (0, 0) =
      (142728959 : Rat) / 226149580800 := by
  decide +kernel

theorem fails_13 : ¬ (mixed Chart1.family Chart3.family).Solves := by
  intro h
  have hz : residual Chart1.family Chart3.family (0, 0) (0, 0) (0, 0) = 0 :=
    sub_eq_zero.mpr (h (0, 0) (0, 0) (0, 0))
  rw [residual_13] at hz
  norm_num at hz

theorem residual_14 :
    residual Chart1.family Chart4.family (0, 0) (0, 0) (0, 0) =
      (-3 : Rat) / 16 := by
  decide +kernel

theorem fails_14 : ¬ (mixed Chart1.family Chart4.family).Solves := by
  intro h
  have hz : residual Chart1.family Chart4.family (0, 0) (0, 0) (0, 0) = 0 :=
    sub_eq_zero.mpr (h (0, 0) (0, 0) (0, 0))
  rw [residual_14] at hz
  norm_num at hz

theorem residual_23 :
    residual Chart2.family Chart3.family (0, 0) (0, 0) (0, 0) =
      (4303291466216933389615 : Rat) / 20523720668090018091761664 := by
  decide +kernel

theorem fails_23 : ¬ (mixed Chart2.family Chart3.family).Solves := by
  intro h
  have hz : residual Chart2.family Chart3.family (0, 0) (0, 0) (0, 0) = 0 :=
    sub_eq_zero.mpr (h (0, 0) (0, 0) (0, 0))
  rw [residual_23] at hz
  norm_num at hz

theorem residual_24 :
    residual Chart2.family Chart4.family (0, 0) (0, 0) (0, 1) =
      (8 : Rat) / 961 := by
  decide +kernel

theorem fails_24 : ¬ (mixed Chart2.family Chart4.family).Solves := by
  intro h
  have hz : residual Chart2.family Chart4.family (0, 0) (0, 0) (0, 1) = 0 :=
    sub_eq_zero.mpr (h (0, 0) (0, 0) (0, 1))
  rw [residual_24] at hz
  norm_num at hz

theorem residual_34 :
    residual Chart3.family Chart4.family (0, 0) (0, 0) (0, 2) =
      (-832 : Rat) / 1518435 := by
  decide +kernel

theorem fails_34 : ¬ (mixed Chart3.family Chart4.family).Solves := by
  intro h
  have hz : residual Chart3.family Chart4.family (0, 0) (0, 0) (0, 2) = 0 :=
    sub_eq_zero.mpr (h (0, 0) (0, 0) (0, 2))
  rw [residual_34] at hz
  norm_num at hz

end Brent.Paper2.RestrictedTangents.Superposition

#print axioms Brent.Paper2.RestrictedTangents.Superposition.fails_12
#print axioms Brent.Paper2.RestrictedTangents.Superposition.fails_13
#print axioms Brent.Paper2.RestrictedTangents.Superposition.fails_14
#print axioms Brent.Paper2.RestrictedTangents.Superposition.fails_23
#print axioms Brent.Paper2.RestrictedTangents.Superposition.fails_24
#print axioms Brent.Paper2.RestrictedTangents.Superposition.fails_34
