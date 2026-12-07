import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData64 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x2296eec30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xdd69113c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_64_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) 0 = chunkData64.getD 0 zero := by
  decide +kernel

private theorem chunk_64_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) 1 = chunkData64.getD 1 zero := by
  decide +kernel

private theorem chunk_64_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) 2 = chunkData64.getD 2 zero := by
  decide +kernel

private theorem chunk_64_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) 3 = chunkData64.getD 3 zero := by
  decide +kernel

private theorem chunk_64_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) 4 = chunkData64.getD 4 zero := by
  decide +kernel

private theorem chunk_64_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) 5 = chunkData64.getD 5 zero := by
  decide +kernel

private theorem chunks_64 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) b = chunkData64.getD b.val zero := by
  fin_cases b
  · exact chunk_64_0
  · exact chunk_64_1
  · exact chunk_64_2
  · exact chunk_64_3
  · exact chunk_64_4
  · exact chunk_64_5

theorem packed_64 : pack 3 (original 64) = packedSource 64 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 64)) = packedSource 64
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 64) = (fun b => chunkData64.getD b.val zero) from funext chunks_64]
  decide +kernel

theorem step_64 : checkStep 3 original boundedTrace 64 = true := by
  unfold checkStep
  rw [packed_64]
  decide +kernel

private def chunkData65 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x90900000111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_65_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) 0 = chunkData65.getD 0 zero := by
  decide +kernel

private theorem chunk_65_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) 1 = chunkData65.getD 1 zero := by
  decide +kernel

private theorem chunk_65_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) 2 = chunkData65.getD 2 zero := by
  decide +kernel

private theorem chunk_65_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) 3 = chunkData65.getD 3 zero := by
  decide +kernel

private theorem chunk_65_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) 4 = chunkData65.getD 4 zero := by
  decide +kernel

private theorem chunk_65_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) 5 = chunkData65.getD 5 zero := by
  decide +kernel

private theorem chunks_65 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) b = chunkData65.getD b.val zero := by
  fin_cases b
  · exact chunk_65_0
  · exact chunk_65_1
  · exact chunk_65_2
  · exact chunk_65_3
  · exact chunk_65_4
  · exact chunk_65_5

theorem packed_65 : pack 3 (original 65) = packedSource 65 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 65)) = packedSource 65
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 65) = (fun b => chunkData65.getD b.val zero) from funext chunks_65]
  decide +kernel

theorem step_65 : checkStep 3 original boundedTrace 65 = true := by
  unfold checkStep
  rw [packed_65]
  decide +kernel

private def chunkData66 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x909000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_66_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) 0 = chunkData66.getD 0 zero := by
  decide +kernel

private theorem chunk_66_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) 1 = chunkData66.getD 1 zero := by
  decide +kernel

private theorem chunk_66_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) 2 = chunkData66.getD 2 zero := by
  decide +kernel

private theorem chunk_66_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) 3 = chunkData66.getD 3 zero := by
  decide +kernel

private theorem chunk_66_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) 4 = chunkData66.getD 4 zero := by
  decide +kernel

private theorem chunk_66_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) 5 = chunkData66.getD 5 zero := by
  decide +kernel

private theorem chunks_66 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) b = chunkData66.getD b.val zero := by
  fin_cases b
  · exact chunk_66_0
  · exact chunk_66_1
  · exact chunk_66_2
  · exact chunk_66_3
  · exact chunk_66_4
  · exact chunk_66_5

theorem packed_66 : pack 3 (original 66) = packedSource 66 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 66)) = packedSource 66
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 66) = (fun b => chunkData66.getD b.val zero) from funext chunks_66]
  decide +kernel

theorem step_66 : checkStep 3 original boundedTrace 66 = true := by
  unfold checkStep
  rw [packed_66]
  decide +kernel

private def chunkData67 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x80000007887000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x800008778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_67_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) 0 = chunkData67.getD 0 zero := by
  decide +kernel

private theorem chunk_67_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) 1 = chunkData67.getD 1 zero := by
  decide +kernel

private theorem chunk_67_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) 2 = chunkData67.getD 2 zero := by
  decide +kernel

private theorem chunk_67_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) 3 = chunkData67.getD 3 zero := by
  decide +kernel

private theorem chunk_67_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) 4 = chunkData67.getD 4 zero := by
  decide +kernel

private theorem chunk_67_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) 5 = chunkData67.getD 5 zero := by
  decide +kernel

private theorem chunks_67 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) b = chunkData67.getD b.val zero := by
  fin_cases b
  · exact chunk_67_0
  · exact chunk_67_1
  · exact chunk_67_2
  · exact chunk_67_3
  · exact chunk_67_4
  · exact chunk_67_5

theorem packed_67 : pack 3 (original 67) = packedSource 67 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 67)) = packedSource 67
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 67) = (fun b => chunkData67.getD b.val zero) from funext chunks_67]
  decide +kernel

theorem step_67 : checkStep 3 original boundedTrace 67 = true := by
  unfold checkStep
  rw [packed_67]
  decide +kernel

private def chunkData68 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x80000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_68_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) 0 = chunkData68.getD 0 zero := by
  decide +kernel

private theorem chunk_68_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) 1 = chunkData68.getD 1 zero := by
  decide +kernel

private theorem chunk_68_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) 2 = chunkData68.getD 2 zero := by
  decide +kernel

private theorem chunk_68_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) 3 = chunkData68.getD 3 zero := by
  decide +kernel

private theorem chunk_68_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) 4 = chunkData68.getD 4 zero := by
  decide +kernel

private theorem chunk_68_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) 5 = chunkData68.getD 5 zero := by
  decide +kernel

private theorem chunks_68 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) b = chunkData68.getD b.val zero := by
  fin_cases b
  · exact chunk_68_0
  · exact chunk_68_1
  · exact chunk_68_2
  · exact chunk_68_3
  · exact chunk_68_4
  · exact chunk_68_5

theorem packed_68 : pack 3 (original 68) = packedSource 68 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 68)) = packedSource 68
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 68) = (fun b => chunkData68.getD b.val zero) from funext chunks_68]
  decide +kernel

theorem step_68 : checkStep 3 original boundedTrace 68 = true := by
  unfold checkStep
  rw [packed_68]
  decide +kernel

private def chunkData69 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x818100001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4e4e00004a4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_69_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) 0 = chunkData69.getD 0 zero := by
  decide +kernel

private theorem chunk_69_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) 1 = chunkData69.getD 1 zero := by
  decide +kernel

private theorem chunk_69_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) 2 = chunkData69.getD 2 zero := by
  decide +kernel

private theorem chunk_69_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) 3 = chunkData69.getD 3 zero := by
  decide +kernel

private theorem chunk_69_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) 4 = chunkData69.getD 4 zero := by
  decide +kernel

private theorem chunk_69_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) 5 = chunkData69.getD 5 zero := by
  decide +kernel

private theorem chunks_69 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) b = chunkData69.getD b.val zero := by
  fin_cases b
  · exact chunk_69_0
  · exact chunk_69_1
  · exact chunk_69_2
  · exact chunk_69_3
  · exact chunk_69_4
  · exact chunk_69_5

theorem packed_69 : pack 3 (original 69) = packedSource 69 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 69)) = packedSource 69
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 69) = (fun b => chunkData69.getD b.val zero) from funext chunks_69]
  decide +kernel

theorem step_69 : checkStep 3 original boundedTrace 69 = true := by
  unfold checkStep
  rw [packed_69]
  decide +kernel

private def chunkData70 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x818117180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4e4ee8e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_70_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) 0 = chunkData70.getD 0 zero := by
  decide +kernel

private theorem chunk_70_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) 1 = chunkData70.getD 1 zero := by
  decide +kernel

private theorem chunk_70_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) 2 = chunkData70.getD 2 zero := by
  decide +kernel

private theorem chunk_70_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) 3 = chunkData70.getD 3 zero := by
  decide +kernel

private theorem chunk_70_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) 4 = chunkData70.getD 4 zero := by
  decide +kernel

private theorem chunk_70_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) 5 = chunkData70.getD 5 zero := by
  decide +kernel

private theorem chunks_70 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) b = chunkData70.getD b.val zero := by
  fin_cases b
  · exact chunk_70_0
  · exact chunk_70_1
  · exact chunk_70_2
  · exact chunk_70_3
  · exact chunk_70_4
  · exact chunk_70_5

theorem packed_70 : pack 3 (original 70) = packedSource 70 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 70)) = packedSource 70
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 70) = (fun b => chunkData70.getD b.val zero) from funext chunks_70]
  decide +kernel

theorem step_70 : checkStep 3 original boundedTrace 70 = true := by
  unfold checkStep
  rw [packed_70]
  decide +kernel

private def chunkData71 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x40400004404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20200000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_71_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) 0 = chunkData71.getD 0 zero := by
  decide +kernel

private theorem chunk_71_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) 1 = chunkData71.getD 1 zero := by
  decide +kernel

private theorem chunk_71_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) 2 = chunkData71.getD 2 zero := by
  decide +kernel

private theorem chunk_71_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) 3 = chunkData71.getD 3 zero := by
  decide +kernel

private theorem chunk_71_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) 4 = chunkData71.getD 4 zero := by
  decide +kernel

private theorem chunk_71_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) 5 = chunkData71.getD 5 zero := by
  decide +kernel

private theorem chunks_71 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) b = chunkData71.getD b.val zero := by
  fin_cases b
  · exact chunk_71_0
  · exact chunk_71_1
  · exact chunk_71_2
  · exact chunk_71_3
  · exact chunk_71_4
  · exact chunk_71_5

theorem packed_71 : pack 3 (original 71) = packedSource 71 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 71)) = packedSource 71
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 71) = (fun b => chunkData71.getD b.val zero) from funext chunks_71]
  decide +kernel

theorem step_71 : checkStep 3 original boundedTrace 71 = true := by
  unfold checkStep
  rw [packed_71]
  decide +kernel

theorem checkpoint_8 : runRows 3 2304 sourceNat (List.range' 64 8) (state 64) = state 72 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
