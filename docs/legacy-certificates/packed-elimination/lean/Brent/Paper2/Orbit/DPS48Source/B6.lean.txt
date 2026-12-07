import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData48 : Array Row := #[(⟨0x920011000000, 0x290000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_48_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) 0 = chunkData48.getD 0 zero := by
  decide +kernel

private theorem chunk_48_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) 1 = chunkData48.getD 1 zero := by
  decide +kernel

private theorem chunk_48_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) 2 = chunkData48.getD 2 zero := by
  decide +kernel

private theorem chunk_48_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) 3 = chunkData48.getD 3 zero := by
  decide +kernel

private theorem chunk_48_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) 4 = chunkData48.getD 4 zero := by
  decide +kernel

private theorem chunk_48_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) 5 = chunkData48.getD 5 zero := by
  decide +kernel

private theorem chunks_48 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) b = chunkData48.getD b.val zero := by
  fin_cases b
  · exact chunk_48_0
  · exact chunk_48_1
  · exact chunk_48_2
  · exact chunk_48_3
  · exact chunk_48_4
  · exact chunk_48_5

theorem packed_48 : pack 3 (original 48) = packedSource 48 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 48)) = packedSource 48
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 48) = (fun b => chunkData48.getD b.val zero) from funext chunks_48]
  decide +kernel

theorem step_48 : checkStep 3 original boundedTrace 48 = true := by
  unfold checkStep
  rw [packed_48]
  decide +kernel

private def chunkData49 : Array Row := #[(⟨0x900001001000000000000, 0x9000000110000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_49_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) 0 = chunkData49.getD 0 zero := by
  decide +kernel

private theorem chunk_49_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) 1 = chunkData49.getD 1 zero := by
  decide +kernel

private theorem chunk_49_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) 2 = chunkData49.getD 2 zero := by
  decide +kernel

private theorem chunk_49_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) 3 = chunkData49.getD 3 zero := by
  decide +kernel

private theorem chunk_49_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) 4 = chunkData49.getD 4 zero := by
  decide +kernel

private theorem chunk_49_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) 5 = chunkData49.getD 5 zero := by
  decide +kernel

private theorem chunks_49 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) b = chunkData49.getD b.val zero := by
  fin_cases b
  · exact chunk_49_0
  · exact chunk_49_1
  · exact chunk_49_2
  · exact chunk_49_3
  · exact chunk_49_4
  · exact chunk_49_5

theorem packed_49 : pack 3 (original 49) = packedSource 49 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 49)) = packedSource 49
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 49) = (fun b => chunkData49.getD b.val zero) from funext chunks_49]
  decide +kernel

theorem step_49 : checkStep 3 original boundedTrace 49 = true := by
  unfold checkStep
  rw [packed_49]
  decide +kernel

private def chunkData50 : Array Row := #[(⟨0x9000a0000000000000000, 0x9000a00000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_50_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) 0 = chunkData50.getD 0 zero := by
  decide +kernel

private theorem chunk_50_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) 1 = chunkData50.getD 1 zero := by
  decide +kernel

private theorem chunk_50_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) 2 = chunkData50.getD 2 zero := by
  decide +kernel

private theorem chunk_50_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) 3 = chunkData50.getD 3 zero := by
  decide +kernel

private theorem chunk_50_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) 4 = chunkData50.getD 4 zero := by
  decide +kernel

private theorem chunk_50_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) 5 = chunkData50.getD 5 zero := by
  decide +kernel

private theorem chunks_50 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) b = chunkData50.getD b.val zero := by
  fin_cases b
  · exact chunk_50_0
  · exact chunk_50_1
  · exact chunk_50_2
  · exact chunk_50_3
  · exact chunk_50_4
  · exact chunk_50_5

theorem packed_50 : pack 3 (original 50) = packedSource 50 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 50)) = packedSource 50
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 50) = (fun b => chunkData50.getD b.val zero) from funext chunks_50]
  decide +kernel

theorem step_50 : checkStep 3 original boundedTrace 50 = true := by
  unfold checkStep
  rw [packed_50]
  decide +kernel

private def chunkData51 : Array Row := #[(⟨0x202000004440000000000000000000000000, 0x404000000004000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_51_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) 0 = chunkData51.getD 0 zero := by
  decide +kernel

private theorem chunk_51_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) 1 = chunkData51.getD 1 zero := by
  decide +kernel

private theorem chunk_51_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) 2 = chunkData51.getD 2 zero := by
  decide +kernel

private theorem chunk_51_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) 3 = chunkData51.getD 3 zero := by
  decide +kernel

private theorem chunk_51_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) 4 = chunkData51.getD 4 zero := by
  decide +kernel

private theorem chunk_51_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) 5 = chunkData51.getD 5 zero := by
  decide +kernel

private theorem chunks_51 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) b = chunkData51.getD b.val zero := by
  fin_cases b
  · exact chunk_51_0
  · exact chunk_51_1
  · exact chunk_51_2
  · exact chunk_51_3
  · exact chunk_51_4
  · exact chunk_51_5

theorem packed_51 : pack 3 (original 51) = packedSource 51 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 51)) = packedSource 51
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 51) = (fun b => chunkData51.getD b.val zero) from funext chunks_51]
  decide +kernel

theorem step_51 : checkStep 3 original boundedTrace 51 = true := by
  unfold checkStep
  rw [packed_51]
  decide +kernel

private def chunkData52 : Array Row := #[(⟨0x202002020000000000000000000000000000, 0x404000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_52_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) 0 = chunkData52.getD 0 zero := by
  decide +kernel

private theorem chunk_52_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) 1 = chunkData52.getD 1 zero := by
  decide +kernel

private theorem chunk_52_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) 2 = chunkData52.getD 2 zero := by
  decide +kernel

private theorem chunk_52_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) 3 = chunkData52.getD 3 zero := by
  decide +kernel

private theorem chunk_52_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) 4 = chunkData52.getD 4 zero := by
  decide +kernel

private theorem chunk_52_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) 5 = chunkData52.getD 5 zero := by
  decide +kernel

private theorem chunks_52 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) b = chunkData52.getD b.val zero := by
  fin_cases b
  · exact chunk_52_0
  · exact chunk_52_1
  · exact chunk_52_2
  · exact chunk_52_3
  · exact chunk_52_4
  · exact chunk_52_5

theorem packed_52 : pack 3 (original 52) = packedSource 52 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 52)) = packedSource 52
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 52) = (fun b => chunkData52.getD b.val zero) from funext chunks_52]
  decide +kernel

theorem step_52 : checkStep 3 original boundedTrace 52 = true := by
  unfold checkStep
  rw [packed_52]
  decide +kernel

private def chunkData53 : Array Row := #[(⟨0x44ee000088cc000000000000000000000000000000000000, 0x880000004400000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_53_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) 0 = chunkData53.getD 0 zero := by
  decide +kernel

private theorem chunk_53_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) 1 = chunkData53.getD 1 zero := by
  decide +kernel

private theorem chunk_53_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) 2 = chunkData53.getD 2 zero := by
  decide +kernel

private theorem chunk_53_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) 3 = chunkData53.getD 3 zero := by
  decide +kernel

private theorem chunk_53_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) 4 = chunkData53.getD 4 zero := by
  decide +kernel

private theorem chunk_53_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) 5 = chunkData53.getD 5 zero := by
  decide +kernel

private theorem chunks_53 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) b = chunkData53.getD b.val zero := by
  fin_cases b
  · exact chunk_53_0
  · exact chunk_53_1
  · exact chunk_53_2
  · exact chunk_53_3
  · exact chunk_53_4
  · exact chunk_53_5

theorem packed_53 : pack 3 (original 53) = packedSource 53 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 53)) = packedSource 53
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 53) = (fun b => chunkData53.getD b.val zero) from funext chunks_53]
  decide +kernel

theorem step_53 : checkStep 3 original boundedTrace 53 = true := by
  unfold checkStep
  rw [packed_53]
  decide +kernel

private def chunkData54 : Array Row := #[(⟨0x44ee16000000000000000000000000000000000000000000, 0x880040000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_54_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) 0 = chunkData54.getD 0 zero := by
  decide +kernel

private theorem chunk_54_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) 1 = chunkData54.getD 1 zero := by
  decide +kernel

private theorem chunk_54_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) 2 = chunkData54.getD 2 zero := by
  decide +kernel

private theorem chunk_54_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) 3 = chunkData54.getD 3 zero := by
  decide +kernel

private theorem chunk_54_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) 4 = chunkData54.getD 4 zero := by
  decide +kernel

private theorem chunk_54_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) 5 = chunkData54.getD 5 zero := by
  decide +kernel

private theorem chunks_54 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) b = chunkData54.getD b.val zero := by
  fin_cases b
  · exact chunk_54_0
  · exact chunk_54_1
  · exact chunk_54_2
  · exact chunk_54_3
  · exact chunk_54_4
  · exact chunk_54_5

theorem packed_54 : pack 3 (original 54) = packedSource 54 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 54)) = packedSource 54
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 54) = (fun b => chunkData54.getD b.val zero) from funext chunks_54]
  decide +kernel

theorem step_54 : checkStep 3 original boundedTrace 54 = true := by
  unfold checkStep
  rw [packed_54]
  decide +kernel

private def chunkData55 : Array Row := #[(⟨0x880000008878000000000000000000000000000000000000000000000000, 0x7787000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_55_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) 0 = chunkData55.getD 0 zero := by
  decide +kernel

private theorem chunk_55_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) 1 = chunkData55.getD 1 zero := by
  decide +kernel

private theorem chunk_55_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) 2 = chunkData55.getD 2 zero := by
  decide +kernel

private theorem chunk_55_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) 3 = chunkData55.getD 3 zero := by
  decide +kernel

private theorem chunk_55_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) 4 = chunkData55.getD 4 zero := by
  decide +kernel

private theorem chunk_55_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) 5 = chunkData55.getD 5 zero := by
  decide +kernel

private theorem chunks_55 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) b = chunkData55.getD b.val zero := by
  fin_cases b
  · exact chunk_55_0
  · exact chunk_55_1
  · exact chunk_55_2
  · exact chunk_55_3
  · exact chunk_55_4
  · exact chunk_55_5

theorem packed_55 : pack 3 (original 55) = packedSource 55 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 55)) = packedSource 55
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 55) = (fun b => chunkData55.getD b.val zero) from funext chunks_55]
  decide +kernel

theorem step_55 : checkStep 3 original boundedTrace 55 = true := by
  unfold checkStep
  rw [packed_55]
  decide +kernel

theorem checkpoint_6 : runRows 3 2304 sourceNat (List.range' 48 8) (state 48) = state 56 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
