import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData96 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x552d1e330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xaad2e1cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_96_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) 0 = chunkData96.getD 0 zero := by
  decide +kernel

private theorem chunk_96_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) 1 = chunkData96.getD 1 zero := by
  decide +kernel

private theorem chunk_96_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) 2 = chunkData96.getD 2 zero := by
  decide +kernel

private theorem chunk_96_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) 3 = chunkData96.getD 3 zero := by
  decide +kernel

private theorem chunk_96_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) 4 = chunkData96.getD 4 zero := by
  decide +kernel

private theorem chunk_96_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) 5 = chunkData96.getD 5 zero := by
  decide +kernel

private theorem chunks_96 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) b = chunkData96.getD b.val zero := by
  fin_cases b
  · exact chunk_96_0
  · exact chunk_96_1
  · exact chunk_96_2
  · exact chunk_96_3
  · exact chunk_96_4
  · exact chunk_96_5

theorem packed_96 : pack 3 (original 96) = packedSource 96 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 96)) = packedSource 96
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 96) = (fun b => chunkData96.getD b.val zero) from funext chunks_96]
  decide +kernel

theorem step_96 : checkStep 3 original boundedTrace 96 = true := by
  unfold checkStep
  rw [packed_96]
  decide +kernel

private def chunkData97 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x4000000d222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400000002ddd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_97_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) 0 = chunkData97.getD 0 zero := by
  decide +kernel

private theorem chunk_97_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) 1 = chunkData97.getD 1 zero := by
  decide +kernel

private theorem chunk_97_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) 2 = chunkData97.getD 2 zero := by
  decide +kernel

private theorem chunk_97_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) 3 = chunkData97.getD 3 zero := by
  decide +kernel

private theorem chunk_97_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) 4 = chunkData97.getD 4 zero := by
  decide +kernel

private theorem chunk_97_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) 5 = chunkData97.getD 5 zero := by
  decide +kernel

private theorem chunks_97 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) b = chunkData97.getD b.val zero := by
  fin_cases b
  · exact chunk_97_0
  · exact chunk_97_1
  · exact chunk_97_2
  · exact chunk_97_3
  · exact chunk_97_4
  · exact chunk_97_5

theorem packed_97 : pack 3 (original 97) = packedSource 97 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 97)) = packedSource 97
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 97) = (fun b => chunkData97.getD b.val zero) from funext chunks_97]
  decide +kernel

theorem step_97 : checkStep 3 original boundedTrace 97 = true := by
  unfold checkStep
  rw [packed_97]
  decide +kernel

private def chunkData98 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x400ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_98_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) 0 = chunkData98.getD 0 zero := by
  decide +kernel

private theorem chunk_98_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) 1 = chunkData98.getD 1 zero := by
  decide +kernel

private theorem chunk_98_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) 2 = chunkData98.getD 2 zero := by
  decide +kernel

private theorem chunk_98_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) 3 = chunkData98.getD 3 zero := by
  decide +kernel

private theorem chunk_98_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) 4 = chunkData98.getD 4 zero := by
  decide +kernel

private theorem chunk_98_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) 5 = chunkData98.getD 5 zero := by
  decide +kernel

private theorem chunks_98 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) b = chunkData98.getD b.val zero := by
  fin_cases b
  · exact chunk_98_0
  · exact chunk_98_1
  · exact chunk_98_2
  · exact chunk_98_3
  · exact chunk_98_4
  · exact chunk_98_5

theorem packed_98 : pack 3 (original 98) = packedSource 98 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 98)) = packedSource 98
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 98) = (fun b => chunkData98.getD b.val zero) from funext chunks_98]
  decide +kernel

theorem step_98 : checkStep 3 original boundedTrace 98 = true := by
  unfold checkStep
  rw [packed_98]
  decide +kernel

private def chunkData99 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x550000002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_99_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) 0 = chunkData99.getD 0 zero := by
  decide +kernel

private theorem chunk_99_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) 1 = chunkData99.getD 1 zero := by
  decide +kernel

private theorem chunk_99_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) 2 = chunkData99.getD 2 zero := by
  decide +kernel

private theorem chunk_99_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) 3 = chunkData99.getD 3 zero := by
  decide +kernel

private theorem chunk_99_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) 4 = chunkData99.getD 4 zero := by
  decide +kernel

private theorem chunk_99_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) 5 = chunkData99.getD 5 zero := by
  decide +kernel

private theorem chunks_99 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) b = chunkData99.getD b.val zero := by
  fin_cases b
  · exact chunk_99_0
  · exact chunk_99_1
  · exact chunk_99_2
  · exact chunk_99_3
  · exact chunk_99_4
  · exact chunk_99_5

theorem packed_99 : pack 3 (original 99) = packedSource 99 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 99)) = packedSource 99
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 99) = (fun b => chunkData99.getD b.val zero) from funext chunks_99]
  decide +kernel

theorem step_99 : checkStep 3 original boundedTrace 99 = true := by
  unfold checkStep
  rw [packed_99]
  decide +kernel

private def chunkData100 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_100_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) 0 = chunkData100.getD 0 zero := by
  decide +kernel

private theorem chunk_100_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) 1 = chunkData100.getD 1 zero := by
  decide +kernel

private theorem chunk_100_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) 2 = chunkData100.getD 2 zero := by
  decide +kernel

private theorem chunk_100_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) 3 = chunkData100.getD 3 zero := by
  decide +kernel

private theorem chunk_100_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) 4 = chunkData100.getD 4 zero := by
  decide +kernel

private theorem chunk_100_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) 5 = chunkData100.getD 5 zero := by
  decide +kernel

private theorem chunks_100 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) b = chunkData100.getD b.val zero := by
  fin_cases b
  · exact chunk_100_0
  · exact chunk_100_1
  · exact chunk_100_2
  · exact chunk_100_3
  · exact chunk_100_4
  · exact chunk_100_5

theorem packed_100 : pack 3 (original 100) = packedSource 100 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 100)) = packedSource 100
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 100) = (fun b => chunkData100.getD b.val zero) from funext chunks_100]
  decide +kernel

theorem step_100 : checkStep 3 original boundedTrace 100 = true := by
  unfold checkStep
  rw [packed_100]
  decide +kernel

private def chunkData101 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x962200001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x69dd000021cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_101_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) 0 = chunkData101.getD 0 zero := by
  decide +kernel

private theorem chunk_101_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) 1 = chunkData101.getD 1 zero := by
  decide +kernel

private theorem chunk_101_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) 2 = chunkData101.getD 2 zero := by
  decide +kernel

private theorem chunk_101_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) 3 = chunkData101.getD 3 zero := by
  decide +kernel

private theorem chunk_101_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) 4 = chunkData101.getD 4 zero := by
  decide +kernel

private theorem chunk_101_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) 5 = chunkData101.getD 5 zero := by
  decide +kernel

private theorem chunks_101 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) b = chunkData101.getD b.val zero := by
  fin_cases b
  · exact chunk_101_0
  · exact chunk_101_1
  · exact chunk_101_2
  · exact chunk_101_3
  · exact chunk_101_4
  · exact chunk_101_5

theorem packed_101 : pack 3 (original 101) = packedSource 101 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 101)) = packedSource 101
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 101) = (fun b => chunkData101.getD b.val zero) from funext chunks_101]
  decide +kernel

theorem step_101 : checkStep 3 original boundedTrace 101 = true := by
  unfold checkStep
  rw [packed_101]
  decide +kernel

private def chunkData102 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x9622ffe10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x69dd001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_102_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) 0 = chunkData102.getD 0 zero := by
  decide +kernel

private theorem chunk_102_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) 1 = chunkData102.getD 1 zero := by
  decide +kernel

private theorem chunk_102_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) 2 = chunkData102.getD 2 zero := by
  decide +kernel

private theorem chunk_102_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) 3 = chunkData102.getD 3 zero := by
  decide +kernel

private theorem chunk_102_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) 4 = chunkData102.getD 4 zero := by
  decide +kernel

private theorem chunk_102_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) 5 = chunkData102.getD 5 zero := by
  decide +kernel

private theorem chunks_102 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) b = chunkData102.getD b.val zero := by
  fin_cases b
  · exact chunk_102_0
  · exact chunk_102_1
  · exact chunk_102_2
  · exact chunk_102_3
  · exact chunk_102_4
  · exact chunk_102_5

theorem packed_102 : pack 3 (original 102) = packedSource 102 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 102)) = packedSource 102
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 102) = (fun b => chunkData102.getD b.val zero) from funext chunks_102]
  decide +kernel

theorem step_102 : checkStep 3 original boundedTrace 102 = true := by
  unfold checkStep
  rw [packed_102]
  decide +kernel

private def chunkData103 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x290000111e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x920000eee1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_103_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) 0 = chunkData103.getD 0 zero := by
  decide +kernel

private theorem chunk_103_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) 1 = chunkData103.getD 1 zero := by
  decide +kernel

private theorem chunk_103_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) 2 = chunkData103.getD 2 zero := by
  decide +kernel

private theorem chunk_103_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) 3 = chunkData103.getD 3 zero := by
  decide +kernel

private theorem chunk_103_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) 4 = chunkData103.getD 4 zero := by
  decide +kernel

private theorem chunk_103_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) 5 = chunkData103.getD 5 zero := by
  decide +kernel

private theorem chunks_103 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) b = chunkData103.getD b.val zero := by
  fin_cases b
  · exact chunk_103_0
  · exact chunk_103_1
  · exact chunk_103_2
  · exact chunk_103_3
  · exact chunk_103_4
  · exact chunk_103_5

theorem packed_103 : pack 3 (original 103) = packedSource 103 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 103)) = packedSource 103
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 103) = (fun b => chunkData103.getD b.val zero) from funext chunks_103]
  decide +kernel

theorem step_103 : checkStep 3 original boundedTrace 103 = true := by
  unfold checkStep
  rw [packed_103]
  decide +kernel

theorem checkpoint_12 : runRows 3 2304 sourceNat (List.range' 96 8) (state 96) = state 104 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
