import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData56 : Array Row := #[(⟨0x880000cc0000000000000000000000000000000000000000000000000000, 0x110000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_56_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) 0 = chunkData56.getD 0 zero := by
  decide +kernel

private theorem chunk_56_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) 1 = chunkData56.getD 1 zero := by
  decide +kernel

private theorem chunk_56_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) 2 = chunkData56.getD 2 zero := by
  decide +kernel

private theorem chunk_56_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) 3 = chunkData56.getD 3 zero := by
  decide +kernel

private theorem chunk_56_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) 4 = chunkData56.getD 4 zero := by
  decide +kernel

private theorem chunk_56_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) 5 = chunkData56.getD 5 zero := by
  decide +kernel

private theorem chunks_56 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) b = chunkData56.getD b.val zero := by
  fin_cases b
  · exact chunk_56_0
  · exact chunk_56_1
  · exact chunk_56_2
  · exact chunk_56_3
  · exact chunk_56_4
  · exact chunk_56_5

theorem packed_56 : pack 3 (original 56) = packedSource 56 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 56)) = packedSource 56
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 56) = (fun b => chunkData56.getD b.val zero) from funext chunks_56]
  decide +kernel

theorem step_56 : checkStep 3 original boundedTrace 56 = true := by
  unfold checkStep
  rw [packed_56]
  decide +kernel

private def chunkData57 : Array Row := #[(⟨0x205000004bb4000000000000000000000000000000000000000000000000000000000000, 0x50200000b44b000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_57_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) 0 = chunkData57.getD 0 zero := by
  decide +kernel

private theorem chunk_57_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) 1 = chunkData57.getD 1 zero := by
  decide +kernel

private theorem chunk_57_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) 2 = chunkData57.getD 2 zero := by
  decide +kernel

private theorem chunk_57_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) 3 = chunkData57.getD 3 zero := by
  decide +kernel

private theorem chunk_57_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) 4 = chunkData57.getD 4 zero := by
  decide +kernel

private theorem chunk_57_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) 5 = chunkData57.getD 5 zero := by
  decide +kernel

private theorem chunks_57 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) b = chunkData57.getD b.val zero := by
  fin_cases b
  · exact chunk_57_0
  · exact chunk_57_1
  · exact chunk_57_2
  · exact chunk_57_3
  · exact chunk_57_4
  · exact chunk_57_5

theorem packed_57 : pack 3 (original 57) = packedSource 57 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 57)) = packedSource 57
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 57) = (fun b => chunkData57.getD b.val zero) from funext chunks_57]
  decide +kernel

theorem step_57 : checkStep 3 original boundedTrace 57 = true := by
  unfold checkStep
  rw [packed_57]
  decide +kernel

private def chunkData58 : Array Row := #[(⟨0x2050a0a00000000000000000000000000000000000000000000000000000000000000000, 0x502000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_58_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) 0 = chunkData58.getD 0 zero := by
  decide +kernel

private theorem chunk_58_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) 1 = chunkData58.getD 1 zero := by
  decide +kernel

private theorem chunk_58_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) 2 = chunkData58.getD 2 zero := by
  decide +kernel

private theorem chunk_58_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) 3 = chunkData58.getD 3 zero := by
  decide +kernel

private theorem chunk_58_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) 4 = chunkData58.getD 4 zero := by
  decide +kernel

private theorem chunk_58_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) 5 = chunkData58.getD 5 zero := by
  decide +kernel

private theorem chunks_58 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) b = chunkData58.getD b.val zero := by
  fin_cases b
  · exact chunk_58_0
  · exact chunk_58_1
  · exact chunk_58_2
  · exact chunk_58_3
  · exact chunk_58_4
  · exact chunk_58_5

theorem packed_58 : pack 3 (original 58) = packedSource 58 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 58)) = packedSource 58
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 58) = (fun b => chunkData58.getD b.val zero) from funext chunks_58]
  decide +kernel

theorem step_58 : checkStep 3 original boundedTrace 58 = true := by
  unfold checkStep
  rw [packed_58]
  decide +kernel

private def chunkData59 : Array Row := #[(⟨0x80200008880000000000000000000000000000000000000000000000000000000000000000000000000, 0x20800000008000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_59_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) 0 = chunkData59.getD 0 zero := by
  decide +kernel

private theorem chunk_59_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) 1 = chunkData59.getD 1 zero := by
  decide +kernel

private theorem chunk_59_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) 2 = chunkData59.getD 2 zero := by
  decide +kernel

private theorem chunk_59_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) 3 = chunkData59.getD 3 zero := by
  decide +kernel

private theorem chunk_59_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) 4 = chunkData59.getD 4 zero := by
  decide +kernel

private theorem chunk_59_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) 5 = chunkData59.getD 5 zero := by
  decide +kernel

private theorem chunks_59 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) b = chunkData59.getD b.val zero := by
  fin_cases b
  · exact chunk_59_0
  · exact chunk_59_1
  · exact chunk_59_2
  · exact chunk_59_3
  · exact chunk_59_4
  · exact chunk_59_5

theorem packed_59 : pack 3 (original 59) = packedSource 59 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 59)) = packedSource 59
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 59) = (fun b => chunkData59.getD b.val zero) from funext chunks_59]
  decide +kernel

theorem step_59 : checkStep 3 original boundedTrace 59 = true := by
  unfold checkStep
  rw [packed_59]
  decide +kernel

private def chunkData60 : Array Row := #[(⟨0x80200200000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20820000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_60_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) 0 = chunkData60.getD 0 zero := by
  decide +kernel

private theorem chunk_60_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) 1 = chunkData60.getD 1 zero := by
  decide +kernel

private theorem chunk_60_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) 2 = chunkData60.getD 2 zero := by
  decide +kernel

private theorem chunk_60_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) 3 = chunkData60.getD 3 zero := by
  decide +kernel

private theorem chunk_60_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) 4 = chunkData60.getD 4 zero := by
  decide +kernel

private theorem chunk_60_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) 5 = chunkData60.getD 5 zero := by
  decide +kernel

private theorem chunks_60 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) b = chunkData60.getD b.val zero := by
  fin_cases b
  · exact chunk_60_0
  · exact chunk_60_1
  · exact chunk_60_2
  · exact chunk_60_3
  · exact chunk_60_4
  · exact chunk_60_5

theorem packed_60 : pack 3 (original 60) = packedSource 60 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 60)) = packedSource 60
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 60) = (fun b => chunkData60.getD b.val zero) from funext chunks_60]
  decide +kernel

theorem step_60 : checkStep 3 original boundedTrace 60 = true := by
  unfold checkStep
  rw [packed_60]
  decide +kernel

private def chunkData61 : Array Row := #[(⟨0x808000007878000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8787000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_61_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) 0 = chunkData61.getD 0 zero := by
  decide +kernel

private theorem chunk_61_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) 1 = chunkData61.getD 1 zero := by
  decide +kernel

private theorem chunk_61_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) 2 = chunkData61.getD 2 zero := by
  decide +kernel

private theorem chunk_61_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) 3 = chunkData61.getD 3 zero := by
  decide +kernel

private theorem chunk_61_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) 4 = chunkData61.getD 4 zero := by
  decide +kernel

private theorem chunk_61_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) 5 = chunkData61.getD 5 zero := by
  decide +kernel

private theorem chunks_61 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) b = chunkData61.getD b.val zero := by
  fin_cases b
  · exact chunk_61_0
  · exact chunk_61_1
  · exact chunk_61_2
  · exact chunk_61_3
  · exact chunk_61_4
  · exact chunk_61_5

theorem packed_61 : pack 3 (original 61) = packedSource 61 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 61)) = packedSource 61
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 61) = (fun b => chunkData61.getD b.val zero) from funext chunks_61]
  decide +kernel

theorem step_61 : checkStep 3 original boundedTrace 61 = true := by
  unfold checkStep
  rw [packed_61]
  decide +kernel

private def chunkData62 : Array Row := #[(⟨0x808001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_62_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) 0 = chunkData62.getD 0 zero := by
  decide +kernel

private theorem chunk_62_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) 1 = chunkData62.getD 1 zero := by
  decide +kernel

private theorem chunk_62_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) 2 = chunkData62.getD 2 zero := by
  decide +kernel

private theorem chunk_62_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) 3 = chunkData62.getD 3 zero := by
  decide +kernel

private theorem chunk_62_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) 4 = chunkData62.getD 4 zero := by
  decide +kernel

private theorem chunk_62_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) 5 = chunkData62.getD 5 zero := by
  decide +kernel

private theorem chunks_62 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) b = chunkData62.getD b.val zero := by
  fin_cases b
  · exact chunk_62_0
  · exact chunk_62_1
  · exact chunk_62_2
  · exact chunk_62_3
  · exact chunk_62_4
  · exact chunk_62_5

theorem packed_62 : pack 3 (original 62) = packedSource 62 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 62)) = packedSource 62
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 62) = (fun b => chunkData62.getD b.val zero) from funext chunks_62]
  decide +kernel

theorem step_62 : checkStep 3 original boundedTrace 62 = true := by
  unfold checkStep
  rw [packed_62]
  decide +kernel

private def chunkData63 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x22960000110c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xdd69000022c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_63_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) 0 = chunkData63.getD 0 zero := by
  decide +kernel

private theorem chunk_63_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) 1 = chunkData63.getD 1 zero := by
  decide +kernel

private theorem chunk_63_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) 2 = chunkData63.getD 2 zero := by
  decide +kernel

private theorem chunk_63_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) 3 = chunkData63.getD 3 zero := by
  decide +kernel

private theorem chunk_63_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) 4 = chunkData63.getD 4 zero := by
  decide +kernel

private theorem chunk_63_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) 5 = chunkData63.getD 5 zero := by
  decide +kernel

private theorem chunks_63 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) b = chunkData63.getD b.val zero := by
  fin_cases b
  · exact chunk_63_0
  · exact chunk_63_1
  · exact chunk_63_2
  · exact chunk_63_3
  · exact chunk_63_4
  · exact chunk_63_5

theorem packed_63 : pack 3 (original 63) = packedSource 63 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 63)) = packedSource 63
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 63) = (fun b => chunkData63.getD b.val zero) from funext chunks_63]
  decide +kernel

theorem step_63 : checkStep 3 original boundedTrace 63 = true := by
  unfold checkStep
  rw [packed_63]
  decide +kernel

theorem checkpoint_7 : runRows 3 2304 sourceNat (List.range' 56 8) (state 56) = state 64 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
