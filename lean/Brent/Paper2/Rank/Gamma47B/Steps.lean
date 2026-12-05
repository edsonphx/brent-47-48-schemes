import Brent.Paper2.Rank.Base

namespace Brent.Paper2
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem block0 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (0+j.val)) = true := by decide +kernel

private theorem block1 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (64+j.val)) = true := by decide +kernel

private theorem block2 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (128+j.val)) = true := by decide +kernel

private theorem block3 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (192+j.val)) = true := by decide +kernel

private theorem block4 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (256+j.val)) = true := by decide +kernel

private theorem block5 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (320+j.val)) = true := by decide +kernel

private theorem block6 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (384+j.val)) = true := by decide +kernel

private theorem block7 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (448+j.val)) = true := by decide +kernel

private theorem block8 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (512+j.val)) = true := by decide +kernel

private theorem block9 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (576+j.val)) = true := by decide +kernel

private theorem block10 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (640+j.val)) = true := by decide +kernel

private theorem block11 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (704+j.val)) = true := by decide +kernel

private theorem block12 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (768+j.val)) = true := by decide +kernel

private theorem block13 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (832+j.val)) = true := by decide +kernel

private theorem block14 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (896+j.val)) = true := by decide +kernel

private theorem block15 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (960+j.val)) = true := by decide +kernel

private theorem block16 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1024+j.val)) = true := by decide +kernel

private theorem block17 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1088+j.val)) = true := by decide +kernel

private theorem block18 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1152+j.val)) = true := by decide +kernel

private theorem block19 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1216+j.val)) = true := by decide +kernel

private theorem block20 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1280+j.val)) = true := by decide +kernel

private theorem block21 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1344+j.val)) = true := by decide +kernel

private theorem block22 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1408+j.val)) = true := by decide +kernel

private theorem block23 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1472+j.val)) = true := by decide +kernel

private theorem block24 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1536+j.val)) = true := by decide +kernel

private theorem block25 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1600+j.val)) = true := by decide +kernel

private theorem block26 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1664+j.val)) = true := by decide +kernel

private theorem block27 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1728+j.val)) = true := by decide +kernel

private theorem block28 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1792+j.val)) = true := by decide +kernel

private theorem block29 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1856+j.val)) = true := by decide +kernel

private theorem block30 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1920+j.val)) = true := by decide +kernel

private theorem block31 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (1984+j.val)) = true := by decide +kernel

private theorem block32 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2048+j.val)) = true := by decide +kernel

private theorem block33 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2112+j.val)) = true := by decide +kernel

private theorem block34 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2176+j.val)) = true := by decide +kernel

private theorem block35 : ∀ j : Fin 64,
    checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) (Fin.ofNat 2256 (2240+j.val)) = true := by decide +kernel

theorem gamma47B_step_checked : ∀ i : Fin 2256, checkStep 2 (binaryOriginal .gamma47B) (binaryTrace .gamma47B) i = true := by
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
