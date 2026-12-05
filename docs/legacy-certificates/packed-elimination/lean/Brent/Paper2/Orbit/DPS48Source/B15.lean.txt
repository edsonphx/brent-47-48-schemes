import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData120 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x50e0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_120_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) 0 = chunkData120.getD 0 zero := by
  decide +kernel

private theorem chunk_120_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) 1 = chunkData120.getD 1 zero := by
  decide +kernel

private theorem chunk_120_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) 2 = chunkData120.getD 2 zero := by
  decide +kernel

private theorem chunk_120_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) 3 = chunkData120.getD 3 zero := by
  decide +kernel

private theorem chunk_120_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) 4 = chunkData120.getD 4 zero := by
  decide +kernel

private theorem chunk_120_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) 5 = chunkData120.getD 5 zero := by
  decide +kernel

private theorem chunks_120 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) b = chunkData120.getD b.val zero := by
  fin_cases b
  · exact chunk_120_0
  · exact chunk_120_1
  · exact chunk_120_2
  · exact chunk_120_3
  · exact chunk_120_4
  · exact chunk_120_5

theorem packed_120 : pack 3 (original 120) = packedSource 120 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 120)) = packedSource 120
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 120) = (fun b => chunkData120.getD b.val zero) from funext chunks_120]
  decide +kernel

theorem step_120 : checkStep 3 original boundedTrace 120 = true := by
  unfold checkStep
  rw [packed_120]
  decide +kernel

private def chunkData121 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x827200008a2a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7d8d00002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_121_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) 0 = chunkData121.getD 0 zero := by
  decide +kernel

private theorem chunk_121_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) 1 = chunkData121.getD 1 zero := by
  decide +kernel

private theorem chunk_121_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) 2 = chunkData121.getD 2 zero := by
  decide +kernel

private theorem chunk_121_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) 3 = chunkData121.getD 3 zero := by
  decide +kernel

private theorem chunk_121_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) 4 = chunkData121.getD 4 zero := by
  decide +kernel

private theorem chunk_121_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) 5 = chunkData121.getD 5 zero := by
  decide +kernel

private theorem chunks_121 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) b = chunkData121.getD b.val zero := by
  fin_cases b
  · exact chunk_121_0
  · exact chunk_121_1
  · exact chunk_121_2
  · exact chunk_121_3
  · exact chunk_121_4
  · exact chunk_121_5

theorem packed_121 : pack 3 (original 121) = packedSource 121 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 121)) = packedSource 121
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 121) = (fun b => chunkData121.getD b.val zero) from funext chunks_121]
  decide +kernel

theorem step_121 : checkStep 3 original boundedTrace 121 = true := by
  unfold checkStep
  rw [packed_121]
  decide +kernel

private def chunkData122 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x8272e0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7d8d00100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_122_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) 0 = chunkData122.getD 0 zero := by
  decide +kernel

private theorem chunk_122_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) 1 = chunkData122.getD 1 zero := by
  decide +kernel

private theorem chunk_122_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) 2 = chunkData122.getD 2 zero := by
  decide +kernel

private theorem chunk_122_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) 3 = chunkData122.getD 3 zero := by
  decide +kernel

private theorem chunk_122_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) 4 = chunkData122.getD 4 zero := by
  decide +kernel

private theorem chunk_122_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) 5 = chunkData122.getD 5 zero := by
  decide +kernel

private theorem chunks_122 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) b = chunkData122.getD b.val zero := by
  fin_cases b
  · exact chunk_122_0
  · exact chunk_122_1
  · exact chunk_122_2
  · exact chunk_122_3
  · exact chunk_122_4
  · exact chunk_122_5

theorem packed_122 : pack 3 (original 122) = packedSource 122 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 122)) = packedSource 122
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 122) = (fun b => chunkData122.getD b.val zero) from funext chunks_122]
  decide +kernel

theorem step_122 : checkStep 3 original boundedTrace 122 = true := by
  unfold checkStep
  rw [packed_122]
  decide +kernel

private def chunkData123 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x50000002022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x500000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_123_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) 0 = chunkData123.getD 0 zero := by
  decide +kernel

private theorem chunk_123_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) 1 = chunkData123.getD 1 zero := by
  decide +kernel

private theorem chunk_123_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) 2 = chunkData123.getD 2 zero := by
  decide +kernel

private theorem chunk_123_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) 3 = chunkData123.getD 3 zero := by
  decide +kernel

private theorem chunk_123_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) 4 = chunkData123.getD 4 zero := by
  decide +kernel

private theorem chunk_123_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) 5 = chunkData123.getD 5 zero := by
  decide +kernel

private theorem chunks_123 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) b = chunkData123.getD b.val zero := by
  fin_cases b
  · exact chunk_123_0
  · exact chunk_123_1
  · exact chunk_123_2
  · exact chunk_123_3
  · exact chunk_123_4
  · exact chunk_123_5

theorem packed_123 : pack 3 (original 123) = packedSource 123 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 123)) = packedSource 123
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 123) = (fun b => chunkData123.getD b.val zero) from funext chunks_123]
  decide +kernel

theorem step_123 : checkStep 3 original boundedTrace 123 = true := by
  unfold checkStep
  rw [packed_123]
  decide +kernel

private def chunkData124 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x50010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x500100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_124_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) 0 = chunkData124.getD 0 zero := by
  decide +kernel

private theorem chunk_124_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) 1 = chunkData124.getD 1 zero := by
  decide +kernel

private theorem chunk_124_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) 2 = chunkData124.getD 2 zero := by
  decide +kernel

private theorem chunk_124_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) 3 = chunkData124.getD 3 zero := by
  decide +kernel

private theorem chunk_124_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) 4 = chunkData124.getD 4 zero := by
  decide +kernel

private theorem chunk_124_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) 5 = chunkData124.getD 5 zero := by
  decide +kernel

private theorem chunks_124 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) b = chunkData124.getD b.val zero := by
  fin_cases b
  · exact chunk_124_0
  · exact chunk_124_1
  · exact chunk_124_2
  · exact chunk_124_3
  · exact chunk_124_4
  · exact chunk_124_5

theorem packed_124 : pack 3 (original 124) = packedSource 124 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 124)) = packedSource 124
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 124) = (fun b => chunkData124.getD b.val zero) from funext chunks_124]
  decide +kernel

theorem step_124 : checkStep 3 original boundedTrace 124 = true := by
  unfold checkStep
  rw [packed_124]
  decide +kernel

private def chunkData125 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x84c100001203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x481c00002130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_125_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) 0 = chunkData125.getD 0 zero := by
  decide +kernel

private theorem chunk_125_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) 1 = chunkData125.getD 1 zero := by
  decide +kernel

private theorem chunk_125_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) 2 = chunkData125.getD 2 zero := by
  decide +kernel

private theorem chunk_125_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) 3 = chunkData125.getD 3 zero := by
  decide +kernel

private theorem chunk_125_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) 4 = chunkData125.getD 4 zero := by
  decide +kernel

private theorem chunk_125_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) 5 = chunkData125.getD 5 zero := by
  decide +kernel

private theorem chunks_125 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) b = chunkData125.getD b.val zero := by
  fin_cases b
  · exact chunk_125_0
  · exact chunk_125_1
  · exact chunk_125_2
  · exact chunk_125_3
  · exact chunk_125_4
  · exact chunk_125_5

theorem packed_125 : pack 3 (original 125) = packedSource 125 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 125)) = packedSource 125
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 125) = (fun b => chunkData125.getD b.val zero) from funext chunks_125]
  decide +kernel

theorem step_125 : checkStep 3 original boundedTrace 125 = true := by
  unfold checkStep
  rw [packed_125]
  decide +kernel

private def chunkData126 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x84c100a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x481c00080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_126_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) 0 = chunkData126.getD 0 zero := by
  decide +kernel

private theorem chunk_126_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) 1 = chunkData126.getD 1 zero := by
  decide +kernel

private theorem chunk_126_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) 2 = chunkData126.getD 2 zero := by
  decide +kernel

private theorem chunk_126_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) 3 = chunkData126.getD 3 zero := by
  decide +kernel

private theorem chunk_126_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) 4 = chunkData126.getD 4 zero := by
  decide +kernel

private theorem chunk_126_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) 5 = chunkData126.getD 5 zero := by
  decide +kernel

private theorem chunks_126 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) b = chunkData126.getD b.val zero := by
  fin_cases b
  · exact chunk_126_0
  · exact chunk_126_1
  · exact chunk_126_2
  · exact chunk_126_3
  · exact chunk_126_4
  · exact chunk_126_5

theorem packed_126 : pack 3 (original 126) = packedSource 126 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 126)) = packedSource 126
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 126) = (fun b => chunkData126.getD b.val zero) from funext chunks_126]
  decide +kernel

theorem step_126 : checkStep 3 original boundedTrace 126 = true := by
  unfold checkStep
  rw [packed_126]
  decide +kernel

private def chunkData127 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x90900001111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2020000eeee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_127_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) 0 = chunkData127.getD 0 zero := by
  decide +kernel

private theorem chunk_127_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) 1 = chunkData127.getD 1 zero := by
  decide +kernel

private theorem chunk_127_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) 2 = chunkData127.getD 2 zero := by
  decide +kernel

private theorem chunk_127_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) 3 = chunkData127.getD 3 zero := by
  decide +kernel

private theorem chunk_127_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) 4 = chunkData127.getD 4 zero := by
  decide +kernel

private theorem chunk_127_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) 5 = chunkData127.getD 5 zero := by
  decide +kernel

private theorem chunks_127 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) b = chunkData127.getD b.val zero := by
  fin_cases b
  · exact chunk_127_0
  · exact chunk_127_1
  · exact chunk_127_2
  · exact chunk_127_3
  · exact chunk_127_4
  · exact chunk_127_5

theorem packed_127 : pack 3 (original 127) = packedSource 127 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 127)) = packedSource 127
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 127) = (fun b => chunkData127.getD b.val zero) from funext chunks_127]
  decide +kernel

theorem step_127 : checkStep 3 original boundedTrace 127 = true := by
  unfold checkStep
  rw [packed_127]
  decide +kernel

theorem checkpoint_15 : runRows 3 2304 sourceNat (List.range' 120 8) (state 120) = state 128 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
