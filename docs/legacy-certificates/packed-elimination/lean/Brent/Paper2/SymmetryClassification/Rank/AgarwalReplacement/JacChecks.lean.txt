import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B0
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B4
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B8
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B12
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B16
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B20
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B24
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B28
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacSteps.B32

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem steps : ∀ i : Fin 2304, checkStep 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal trace i = true := by
  apply RankWitness.all_of_blocks _ 36 (by decide)
  intro b
  fin_cases b
  · exact step_block_0
  · exact step_block_1
  · exact step_block_2
  · exact step_block_3
  · exact step_block_4
  · exact step_block_5
  · exact step_block_6
  · exact step_block_7
  · exact step_block_8
  · exact step_block_9
  · exact step_block_10
  · exact step_block_11
  · exact step_block_12
  · exact step_block_13
  · exact step_block_14
  · exact step_block_15
  · exact step_block_16
  · exact step_block_17
  · exact step_block_18
  · exact step_block_19
  · exact step_block_20
  · exact step_block_21
  · exact step_block_22
  · exact step_block_23
  · exact step_block_24
  · exact step_block_25
  · exact step_block_26
  · exact step_block_27
  · exact step_block_28
  · exact step_block_29
  · exact step_block_30
  · exact step_block_31
  · exact step_block_32
  · exact step_block_33
  · exact step_block_34
  · exact step_block_35

private theorem pivot_checks_0 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (0+j.val)) = true := by decide +kernel

private theorem pivot_checks_1 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (64+j.val)) = true := by decide +kernel

private theorem pivot_checks_2 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (128+j.val)) = true := by decide +kernel

private theorem pivot_checks_3 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (192+j.val)) = true := by decide +kernel

private theorem pivot_checks_4 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (256+j.val)) = true := by decide +kernel

private theorem pivot_checks_5 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (320+j.val)) = true := by decide +kernel

private theorem pivot_checks_6 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (384+j.val)) = true := by decide +kernel

private theorem pivot_checks_7 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (448+j.val)) = true := by decide +kernel

private theorem pivot_checks_8 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (512+j.val)) = true := by decide +kernel

private theorem pivot_checks_9 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (576+j.val)) = true := by decide +kernel

private theorem pivot_checks_10 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (640+j.val)) = true := by decide +kernel

private theorem pivot_checks_11 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (704+j.val)) = true := by decide +kernel

private theorem pivot_checks_12 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (768+j.val)) = true := by decide +kernel

private theorem pivot_checks_13 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (832+j.val)) = true := by decide +kernel

private theorem pivot_checks_14 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (896+j.val)) = true := by decide +kernel

private theorem pivot_checks_15 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (960+j.val)) = true := by decide +kernel

private theorem pivot_checks_16 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1024+j.val)) = true := by decide +kernel

private theorem pivot_checks_17 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1088+j.val)) = true := by decide +kernel

private theorem pivot_checks_18 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1152+j.val)) = true := by decide +kernel

private theorem pivot_checks_19 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1216+j.val)) = true := by decide +kernel

private theorem pivot_checks_20 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1280+j.val)) = true := by decide +kernel

private theorem pivot_checks_21 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1344+j.val)) = true := by decide +kernel

private theorem pivot_checks_22 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1408+j.val)) = true := by decide +kernel

private theorem pivot_checks_23 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1472+j.val)) = true := by decide +kernel

private theorem pivot_checks_24 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1536+j.val)) = true := by decide +kernel

private theorem pivot_checks_25 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1600+j.val)) = true := by decide +kernel

private theorem pivot_checks_26 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1664+j.val)) = true := by decide +kernel

private theorem pivot_checks_27 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1728+j.val)) = true := by decide +kernel

private theorem pivot_checks_28 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1792+j.val)) = true := by decide +kernel

private theorem pivot_checks_29 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1856+j.val)) = true := by decide +kernel

private theorem pivot_checks_30 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1920+j.val)) = true := by decide +kernel

private theorem pivot_checks_31 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (1984+j.val)) = true := by decide +kernel

private theorem pivot_checks_32 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (2048+j.val)) = true := by decide +kernel

private theorem pivot_checks_33 : ∀ j : Fin 64,
    checkPivot 3 trace (Fin.ofNat 2153 (2112+j.val)) = true := by decide +kernel

theorem pivot_checks : ∀ i : Fin 2153, checkPivot 3 trace i = true := by
  apply RankWitness.all_of_blocks _ 34 (by decide)
  intro b
  fin_cases b
  · exact pivot_checks_0
  · exact pivot_checks_1
  · exact pivot_checks_2
  · exact pivot_checks_3
  · exact pivot_checks_4
  · exact pivot_checks_5
  · exact pivot_checks_6
  · exact pivot_checks_7
  · exact pivot_checks_8
  · exact pivot_checks_9
  · exact pivot_checks_10
  · exact pivot_checks_11
  · exact pivot_checks_12
  · exact pivot_checks_13
  · exact pivot_checks_14
  · exact pivot_checks_15
  · exact pivot_checks_16
  · exact pivot_checks_17
  · exact pivot_checks_18
  · exact pivot_checks_19
  · exact pivot_checks_20
  · exact pivot_checks_21
  · exact pivot_checks_22
  · exact pivot_checks_23
  · exact pivot_checks_24
  · exact pivot_checks_25
  · exact pivot_checks_26
  · exact pivot_checks_27
  · exact pivot_checks_28
  · exact pivot_checks_29
  · exact pivot_checks_30
  · exact pivot_checks_31
  · exact pivot_checks_32
  · exact pivot_checks_33

private theorem cover_checks_0 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (0+j.val)) = true := by decide +kernel

private theorem cover_checks_1 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (64+j.val)) = true := by decide +kernel

private theorem cover_checks_2 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (128+j.val)) = true := by decide +kernel

private theorem cover_checks_3 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (192+j.val)) = true := by decide +kernel

private theorem cover_checks_4 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (256+j.val)) = true := by decide +kernel

private theorem cover_checks_5 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (320+j.val)) = true := by decide +kernel

private theorem cover_checks_6 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (384+j.val)) = true := by decide +kernel

private theorem cover_checks_7 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (448+j.val)) = true := by decide +kernel

private theorem cover_checks_8 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (512+j.val)) = true := by decide +kernel

private theorem cover_checks_9 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (576+j.val)) = true := by decide +kernel

private theorem cover_checks_10 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (640+j.val)) = true := by decide +kernel

private theorem cover_checks_11 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (704+j.val)) = true := by decide +kernel

private theorem cover_checks_12 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (768+j.val)) = true := by decide +kernel

private theorem cover_checks_13 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (832+j.val)) = true := by decide +kernel

private theorem cover_checks_14 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (896+j.val)) = true := by decide +kernel

private theorem cover_checks_15 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (960+j.val)) = true := by decide +kernel

private theorem cover_checks_16 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1024+j.val)) = true := by decide +kernel

private theorem cover_checks_17 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1088+j.val)) = true := by decide +kernel

private theorem cover_checks_18 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1152+j.val)) = true := by decide +kernel

private theorem cover_checks_19 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1216+j.val)) = true := by decide +kernel

private theorem cover_checks_20 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1280+j.val)) = true := by decide +kernel

private theorem cover_checks_21 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1344+j.val)) = true := by decide +kernel

private theorem cover_checks_22 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1408+j.val)) = true := by decide +kernel

private theorem cover_checks_23 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1472+j.val)) = true := by decide +kernel

private theorem cover_checks_24 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1536+j.val)) = true := by decide +kernel

private theorem cover_checks_25 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1600+j.val)) = true := by decide +kernel

private theorem cover_checks_26 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1664+j.val)) = true := by decide +kernel

private theorem cover_checks_27 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1728+j.val)) = true := by decide +kernel

private theorem cover_checks_28 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1792+j.val)) = true := by decide +kernel

private theorem cover_checks_29 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1856+j.val)) = true := by decide +kernel

private theorem cover_checks_30 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1920+j.val)) = true := by decide +kernel

private theorem cover_checks_31 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (1984+j.val)) = true := by decide +kernel

private theorem cover_checks_32 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (2048+j.val)) = true := by decide +kernel

private theorem cover_checks_33 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (2112+j.val)) = true := by decide +kernel

private theorem cover_checks_34 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (2176+j.val)) = true := by decide +kernel

private theorem cover_checks_35 : ∀ j : Fin 64,
    checkCover trace (Fin.ofNat 2304 (2240+j.val)) = true := by decide +kernel

theorem cover_checks : ∀ i : Fin 2304, checkCover trace i = true := by
  apply RankWitness.all_of_blocks _ 36 (by decide)
  intro b
  fin_cases b
  · exact cover_checks_0
  · exact cover_checks_1
  · exact cover_checks_2
  · exact cover_checks_3
  · exact cover_checks_4
  · exact cover_checks_5
  · exact cover_checks_6
  · exact cover_checks_7
  · exact cover_checks_8
  · exact cover_checks_9
  · exact cover_checks_10
  · exact cover_checks_11
  · exact cover_checks_12
  · exact cover_checks_13
  · exact cover_checks_14
  · exact cover_checks_15
  · exact cover_checks_16
  · exact cover_checks_17
  · exact cover_checks_18
  · exact cover_checks_19
  · exact cover_checks_20
  · exact cover_checks_21
  · exact cover_checks_22
  · exact cover_checks_23
  · exact cover_checks_24
  · exact cover_checks_25
  · exact cover_checks_26
  · exact cover_checks_27
  · exact cover_checks_28
  · exact cover_checks_29
  · exact cover_checks_30
  · exact cover_checks_31
  · exact cover_checks_32
  · exact cover_checks_33
  · exact cover_checks_34
  · exact cover_checks_35

private theorem order_checks_0 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (0+j.val)) = true := by decide +kernel

private theorem order_checks_1 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (64+j.val)) = true := by decide +kernel

private theorem order_checks_2 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (128+j.val)) = true := by decide +kernel

private theorem order_checks_3 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (192+j.val)) = true := by decide +kernel

private theorem order_checks_4 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (256+j.val)) = true := by decide +kernel

private theorem order_checks_5 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (320+j.val)) = true := by decide +kernel

private theorem order_checks_6 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (384+j.val)) = true := by decide +kernel

private theorem order_checks_7 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (448+j.val)) = true := by decide +kernel

private theorem order_checks_8 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (512+j.val)) = true := by decide +kernel

private theorem order_checks_9 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (576+j.val)) = true := by decide +kernel

private theorem order_checks_10 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (640+j.val)) = true := by decide +kernel

private theorem order_checks_11 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (704+j.val)) = true := by decide +kernel

private theorem order_checks_12 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (768+j.val)) = true := by decide +kernel

private theorem order_checks_13 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (832+j.val)) = true := by decide +kernel

private theorem order_checks_14 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (896+j.val)) = true := by decide +kernel

private theorem order_checks_15 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (960+j.val)) = true := by decide +kernel

private theorem order_checks_16 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1024+j.val)) = true := by decide +kernel

private theorem order_checks_17 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1088+j.val)) = true := by decide +kernel

private theorem order_checks_18 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1152+j.val)) = true := by decide +kernel

private theorem order_checks_19 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1216+j.val)) = true := by decide +kernel

private theorem order_checks_20 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1280+j.val)) = true := by decide +kernel

private theorem order_checks_21 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1344+j.val)) = true := by decide +kernel

private theorem order_checks_22 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1408+j.val)) = true := by decide +kernel

private theorem order_checks_23 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1472+j.val)) = true := by decide +kernel

private theorem order_checks_24 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1536+j.val)) = true := by decide +kernel

private theorem order_checks_25 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1600+j.val)) = true := by decide +kernel

private theorem order_checks_26 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1664+j.val)) = true := by decide +kernel

private theorem order_checks_27 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1728+j.val)) = true := by decide +kernel

private theorem order_checks_28 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1792+j.val)) = true := by decide +kernel

private theorem order_checks_29 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1856+j.val)) = true := by decide +kernel

private theorem order_checks_30 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1920+j.val)) = true := by decide +kernel

private theorem order_checks_31 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (1984+j.val)) = true := by decide +kernel

private theorem order_checks_32 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (2048+j.val)) = true := by decide +kernel

private theorem order_checks_33 : ∀ j : Fin 64,
    checkOrder trace (Fin.ofNat 2152 (2112+j.val)) = true := by decide +kernel

theorem order_checks : ∀ i : Fin 2152, checkOrder trace i = true := by
  apply RankWitness.all_of_blocks _ 34 (by decide)
  intro b
  fin_cases b
  · exact order_checks_0
  · exact order_checks_1
  · exact order_checks_2
  · exact order_checks_3
  · exact order_checks_4
  · exact order_checks_5
  · exact order_checks_6
  · exact order_checks_7
  · exact order_checks_8
  · exact order_checks_9
  · exact order_checks_10
  · exact order_checks_11
  · exact order_checks_12
  · exact order_checks_13
  · exact order_checks_14
  · exact order_checks_15
  · exact order_checks_16
  · exact order_checks_17
  · exact order_checks_18
  · exact order_checks_19
  · exact order_checks_20
  · exact order_checks_21
  · exact order_checks_22
  · exact order_checks_23
  · exact order_checks_24
  · exact order_checks_25
  · exact order_checks_26
  · exact order_checks_27
  · exact order_checks_28
  · exact order_checks_29
  · exact order_checks_30
  · exact order_checks_31
  · exact order_checks_32
  · exact order_checks_33

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
