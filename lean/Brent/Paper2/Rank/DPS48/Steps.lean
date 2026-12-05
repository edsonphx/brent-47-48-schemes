import Brent.Paper2.Rank.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem block0 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (0+j.val)) = true := by decide +kernel

private theorem block1 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (64+j.val)) = true := by decide +kernel

private theorem block2 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (128+j.val)) = true := by decide +kernel

private theorem block3 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (192+j.val)) = true := by decide +kernel

private theorem block4 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (256+j.val)) = true := by decide +kernel

private theorem block5 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (320+j.val)) = true := by decide +kernel

private theorem block6 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (384+j.val)) = true := by decide +kernel

private theorem block7 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (448+j.val)) = true := by decide +kernel

private theorem block8 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (512+j.val)) = true := by decide +kernel

private theorem block9 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (576+j.val)) = true := by decide +kernel

private theorem block10 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (640+j.val)) = true := by decide +kernel

private theorem block11 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (704+j.val)) = true := by decide +kernel

private theorem block12 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (768+j.val)) = true := by decide +kernel

private theorem block13 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (832+j.val)) = true := by decide +kernel

private theorem block14 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (896+j.val)) = true := by decide +kernel

private theorem block15 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (960+j.val)) = true := by decide +kernel

private theorem block16 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1024+j.val)) = true := by decide +kernel

private theorem block17 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1088+j.val)) = true := by decide +kernel

private theorem block18 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1152+j.val)) = true := by decide +kernel

private theorem block19 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1216+j.val)) = true := by decide +kernel

private theorem block20 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1280+j.val)) = true := by decide +kernel

private theorem block21 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1344+j.val)) = true := by decide +kernel

private theorem block22 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1408+j.val)) = true := by decide +kernel

private theorem block23 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1472+j.val)) = true := by decide +kernel

private theorem block24 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1536+j.val)) = true := by decide +kernel

private theorem block25 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1600+j.val)) = true := by decide +kernel

private theorem block26 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1664+j.val)) = true := by decide +kernel

private theorem block27 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1728+j.val)) = true := by decide +kernel

private theorem block28 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1792+j.val)) = true := by decide +kernel

private theorem block29 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1856+j.val)) = true := by decide +kernel

private theorem block30 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1920+j.val)) = true := by decide +kernel

private theorem block31 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (1984+j.val)) = true := by decide +kernel

private theorem block32 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2048+j.val)) = true := by decide +kernel

private theorem block33 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2112+j.val)) = true := by decide +kernel

private theorem block34 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2176+j.val)) = true := by decide +kernel

private theorem block35 : ∀ j : Fin 64,
    checkStep 3 dpsOriginal dpsTrace (Fin.ofNat 2304 (2240+j.val)) = true := by decide +kernel

theorem dps48_step_checked : ∀ i : Fin 2304, checkStep 3 dpsOriginal dpsTrace i = true := by
  apply RankWitness.all_of_blocks _ 36 (by decide)
  intro b
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35

end Brent.Paper2
