import Brent.Paper2.Geometry.ActualJacobianRank.TraceBinding
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2.ActualJacobianKernel
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Source binding is a theorem; this decision never reconstructs the
sparse integer row or regenerates the elimination trace. -/
private def packedCheck (i : Fin 151) : Bool :=
  (decide (boundedTrace.reduced i).Valid &&
    (boundedTrace.operations i).all (fun a => decide (a.1 < i))) &&
    decide (replay 3 boundedTrace.reduced (packedOriginal i)
      (boundedTrace.operations i) = boundedTrace.reduced i)

private theorem step_eq (i : Fin 151) :
    checkStep 3 cachedOriginal boundedTrace i = packedCheck i := by
  unfold checkStep packedCheck
  rw [packed_original]

private theorem steps_0 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (0+j.val)) = true := by decide +kernel

private theorem steps_1 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (8+j.val)) = true := by decide +kernel

private theorem steps_2 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (16+j.val)) = true := by decide +kernel

private theorem steps_3 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (24+j.val)) = true := by decide +kernel

private theorem steps_4 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (32+j.val)) = true := by decide +kernel

private theorem steps_5 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (40+j.val)) = true := by decide +kernel

private theorem steps_6 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (48+j.val)) = true := by decide +kernel

private theorem steps_7 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (56+j.val)) = true := by decide +kernel

private theorem steps_8 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (64+j.val)) = true := by decide +kernel

private theorem steps_9 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (72+j.val)) = true := by decide +kernel

private theorem steps_10 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (80+j.val)) = true := by decide +kernel

private theorem steps_11 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (88+j.val)) = true := by decide +kernel

private theorem steps_12 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (96+j.val)) = true := by decide +kernel

private theorem steps_13 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (104+j.val)) = true := by decide +kernel

private theorem steps_14 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (112+j.val)) = true := by decide +kernel

private theorem steps_15 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (120+j.val)) = true := by decide +kernel

private theorem steps_16 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (128+j.val)) = true := by decide +kernel

private theorem steps_17 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (136+j.val)) = true := by decide +kernel

private theorem steps_18 : ∀ j : Fin 8, packedCheck (Fin.ofNat 151 (144+j.val)) = true := by decide +kernel

private theorem checkedSteps : ∀ i : Fin 151, packedCheck i = true := by
  apply RankWitness.all_of_blocks8 _ 19 (by decide)
  intro b
  fin_cases b
  · exact steps_0
  · exact steps_1
  · exact steps_2
  · exact steps_3
  · exact steps_4
  · exact steps_5
  · exact steps_6
  · exact steps_7
  · exact steps_8
  · exact steps_9
  · exact steps_10
  · exact steps_11
  · exact steps_12
  · exact steps_13
  · exact steps_14
  · exact steps_15
  · exact steps_16
  · exact steps_17
  · exact steps_18

theorem steps : ∀ i : Fin 151,checkStep 3 original trace i=true := by
  rw [original_eq_cached,trace_eq_cached,cached_eq_bounded]
  intro i
  rw [step_eq]
  exact checkedSteps i

private theorem pivots_0 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (0+j.val)) = true := by decide +kernel

private theorem pivots_1 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (8+j.val)) = true := by decide +kernel

private theorem pivots_2 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (16+j.val)) = true := by decide +kernel

private theorem pivots_3 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (24+j.val)) = true := by decide +kernel

private theorem pivots_4 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (32+j.val)) = true := by decide +kernel

private theorem pivots_5 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (40+j.val)) = true := by decide +kernel

private theorem pivots_6 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (48+j.val)) = true := by decide +kernel

private theorem pivots_7 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (56+j.val)) = true := by decide +kernel

private theorem pivots_8 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (64+j.val)) = true := by decide +kernel

private theorem pivots_9 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (72+j.val)) = true := by decide +kernel

private theorem pivots_10 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (80+j.val)) = true := by decide +kernel

private theorem pivots_11 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (88+j.val)) = true := by decide +kernel

private theorem pivots_12 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (96+j.val)) = true := by decide +kernel

private theorem pivots_13 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (104+j.val)) = true := by decide +kernel

private theorem pivots_14 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (112+j.val)) = true := by decide +kernel

private theorem pivots_15 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (120+j.val)) = true := by decide +kernel

private theorem pivots_16 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (128+j.val)) = true := by decide +kernel

private theorem pivots_17 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (136+j.val)) = true := by decide +kernel

private theorem pivots_18 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 151 (144+j.val)) = true := by decide +kernel

theorem pivots : ∀ i : Fin 151,checkPivot 3 trace i=true := by
  rw [trace_eq_cached,cached_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 19 (by decide)
  intro b
  fin_cases b
  · exact pivots_0
  · exact pivots_1
  · exact pivots_2
  · exact pivots_3
  · exact pivots_4
  · exact pivots_5
  · exact pivots_6
  · exact pivots_7
  · exact pivots_8
  · exact pivots_9
  · exact pivots_10
  · exact pivots_11
  · exact pivots_12
  · exact pivots_13
  · exact pivots_14
  · exact pivots_15
  · exact pivots_16
  · exact pivots_17
  · exact pivots_18

private theorem cover_0 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (0+j.val)) = true := by decide +kernel

private theorem cover_1 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (8+j.val)) = true := by decide +kernel

private theorem cover_2 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (16+j.val)) = true := by decide +kernel

private theorem cover_3 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (24+j.val)) = true := by decide +kernel

private theorem cover_4 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (32+j.val)) = true := by decide +kernel

private theorem cover_5 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (40+j.val)) = true := by decide +kernel

private theorem cover_6 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (48+j.val)) = true := by decide +kernel

private theorem cover_7 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (56+j.val)) = true := by decide +kernel

private theorem cover_8 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (64+j.val)) = true := by decide +kernel

private theorem cover_9 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (72+j.val)) = true := by decide +kernel

private theorem cover_10 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (80+j.val)) = true := by decide +kernel

private theorem cover_11 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (88+j.val)) = true := by decide +kernel

private theorem cover_12 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (96+j.val)) = true := by decide +kernel

private theorem cover_13 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (104+j.val)) = true := by decide +kernel

private theorem cover_14 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (112+j.val)) = true := by decide +kernel

private theorem cover_15 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (120+j.val)) = true := by decide +kernel

private theorem cover_16 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (128+j.val)) = true := by decide +kernel

private theorem cover_17 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (136+j.val)) = true := by decide +kernel

private theorem cover_18 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 151 (144+j.val)) = true := by decide +kernel

theorem cover : ∀ i : Fin 151,checkCover trace i=true := by
  rw [trace_eq_cached,cached_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 19 (by decide)
  intro b
  fin_cases b
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18

private theorem order_0 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (0+j.val)) = true := by decide +kernel

private theorem order_1 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (8+j.val)) = true := by decide +kernel

private theorem order_2 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (16+j.val)) = true := by decide +kernel

private theorem order_3 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (24+j.val)) = true := by decide +kernel

private theorem order_4 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (32+j.val)) = true := by decide +kernel

private theorem order_5 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (40+j.val)) = true := by decide +kernel

private theorem order_6 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (48+j.val)) = true := by decide +kernel

private theorem order_7 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (56+j.val)) = true := by decide +kernel

private theorem order_8 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (64+j.val)) = true := by decide +kernel

private theorem order_9 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (72+j.val)) = true := by decide +kernel

private theorem order_10 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (80+j.val)) = true := by decide +kernel

private theorem order_11 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (88+j.val)) = true := by decide +kernel

private theorem order_12 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (96+j.val)) = true := by decide +kernel

private theorem order_13 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (104+j.val)) = true := by decide +kernel

private theorem order_14 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (112+j.val)) = true := by decide +kernel

private theorem order_15 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (120+j.val)) = true := by decide +kernel

private theorem order_16 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (128+j.val)) = true := by decide +kernel

private theorem order_17 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (136+j.val)) = true := by decide +kernel

private theorem order_18 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 150 (144+j.val)) = true := by decide +kernel

theorem order : ∀ i : Fin 150,checkOrder trace i=true := by
  rw [trace_eq_cached,cached_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 19 (by decide)
  intro b
  fin_cases b
  · exact order_0
  · exact order_1
  · exact order_2
  · exact order_3
  · exact order_4
  · exact order_5
  · exact order_6
  · exact order_7
  · exact order_8
  · exact order_9
  · exact order_10
  · exact order_11
  · exact order_12
  · exact order_13
  · exact order_14
  · exact order_15
  · exact order_16
  · exact order_17
  · exact order_18

end Brent.Paper2.ActualJacobianKernel
