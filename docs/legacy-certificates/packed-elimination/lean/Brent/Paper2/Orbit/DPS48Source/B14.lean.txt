import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData112 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x550000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_112_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) 0 = chunkData112.getD 0 zero := by
  decide +kernel

private theorem chunk_112_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) 1 = chunkData112.getD 1 zero := by
  decide +kernel

private theorem chunk_112_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) 2 = chunkData112.getD 2 zero := by
  decide +kernel

private theorem chunk_112_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) 3 = chunkData112.getD 3 zero := by
  decide +kernel

private theorem chunk_112_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) 4 = chunkData112.getD 4 zero := by
  decide +kernel

private theorem chunk_112_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) 5 = chunkData112.getD 5 zero := by
  decide +kernel

private theorem chunks_112 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) b = chunkData112.getD b.val zero := by
  fin_cases b
  · exact chunk_112_0
  · exact chunk_112_1
  · exact chunk_112_2
  · exact chunk_112_3
  · exact chunk_112_4
  · exact chunk_112_5

theorem packed_112 : pack 3 (original 112) = packedSource 112 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 112)) = packedSource 112
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 112) = (fun b => chunkData112.getD b.val zero) from funext chunks_112]
  decide +kernel

theorem step_112 : checkStep 3 original boundedTrace 112 = true := by
  unfold checkStep
  rw [packed_112]
  decide +kernel

private def chunkData113 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0xe840000480c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xe048000084c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_113_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) 0 = chunkData113.getD 0 zero := by
  decide +kernel

private theorem chunk_113_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) 1 = chunkData113.getD 1 zero := by
  decide +kernel

private theorem chunk_113_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) 2 = chunkData113.getD 2 zero := by
  decide +kernel

private theorem chunk_113_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) 3 = chunkData113.getD 3 zero := by
  decide +kernel

private theorem chunk_113_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) 4 = chunkData113.getD 4 zero := by
  decide +kernel

private theorem chunk_113_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) 5 = chunkData113.getD 5 zero := by
  decide +kernel

private theorem chunks_113 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) b = chunkData113.getD b.val zero := by
  fin_cases b
  · exact chunk_113_0
  · exact chunk_113_1
  · exact chunk_113_2
  · exact chunk_113_3
  · exact chunk_113_4
  · exact chunk_113_5

theorem packed_113 : pack 3 (original 113) = packedSource 113 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 113)) = packedSource 113
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 113) = (fun b => chunkData113.getD b.val zero) from funext chunks_113]
  decide +kernel

theorem step_113 : checkStep 3 original boundedTrace 113 = true := by
  unfold checkStep
  rw [packed_113]
  decide +kernel

private def chunkData114 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0xe84a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xe04801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_114_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) 0 = chunkData114.getD 0 zero := by
  decide +kernel

private theorem chunk_114_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) 1 = chunkData114.getD 1 zero := by
  decide +kernel

private theorem chunk_114_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) 2 = chunkData114.getD 2 zero := by
  decide +kernel

private theorem chunk_114_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) 3 = chunkData114.getD 3 zero := by
  decide +kernel

private theorem chunk_114_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) 4 = chunkData114.getD 4 zero := by
  decide +kernel

private theorem chunk_114_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) 5 = chunkData114.getD 5 zero := by
  decide +kernel

private theorem chunks_114 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) b = chunkData114.getD b.val zero := by
  fin_cases b
  · exact chunk_114_0
  · exact chunk_114_1
  · exact chunk_114_2
  · exact chunk_114_3
  · exact chunk_114_4
  · exact chunk_114_5

theorem packed_114 : pack 3 (original 114) = packedSource 114 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 114)) = packedSource 114
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 114) = (fun b => chunkData114.getD b.val zero) from funext chunks_114]
  decide +kernel

theorem step_114 : checkStep 3 original boundedTrace 114 = true := by
  unfold checkStep
  rw [packed_114]
  decide +kernel

private def chunkData115 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x2d5500004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xd2aa00008433000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_115_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) 0 = chunkData115.getD 0 zero := by
  decide +kernel

private theorem chunk_115_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) 1 = chunkData115.getD 1 zero := by
  decide +kernel

private theorem chunk_115_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) 2 = chunkData115.getD 2 zero := by
  decide +kernel

private theorem chunk_115_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) 3 = chunkData115.getD 3 zero := by
  decide +kernel

private theorem chunk_115_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) 4 = chunkData115.getD 4 zero := by
  decide +kernel

private theorem chunk_115_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) 5 = chunkData115.getD 5 zero := by
  decide +kernel

private theorem chunks_115 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) b = chunkData115.getD b.val zero := by
  fin_cases b
  · exact chunk_115_0
  · exact chunk_115_1
  · exact chunk_115_2
  · exact chunk_115_3
  · exact chunk_115_4
  · exact chunk_115_5

theorem packed_115 : pack 3 (original 115) = packedSource 115 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 115)) = packedSource 115
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 115) = (fun b => chunkData115.getD b.val zero) from funext chunks_115]
  decide +kernel

theorem step_115 : checkStep 3 original boundedTrace 115 = true := by
  unfold checkStep
  rw [packed_115]
  decide +kernel

private def chunkData116 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x2d55f0ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xd2aa0f110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_116_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) 0 = chunkData116.getD 0 zero := by
  decide +kernel

private theorem chunk_116_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) 1 = chunkData116.getD 1 zero := by
  decide +kernel

private theorem chunk_116_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) 2 = chunkData116.getD 2 zero := by
  decide +kernel

private theorem chunk_116_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) 3 = chunkData116.getD 3 zero := by
  decide +kernel

private theorem chunk_116_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) 4 = chunkData116.getD 4 zero := by
  decide +kernel

private theorem chunk_116_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) 5 = chunkData116.getD 5 zero := by
  decide +kernel

private theorem chunks_116 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) b = chunkData116.getD b.val zero := by
  fin_cases b
  · exact chunk_116_0
  · exact chunk_116_1
  · exact chunk_116_2
  · exact chunk_116_3
  · exact chunk_116_4
  · exact chunk_116_5

theorem packed_116 : pack 3 (original 116) = packedSource 116 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 116)) = packedSource 116
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 116) = (fun b => chunkData116.getD b.val zero) from funext chunks_116]
  decide +kernel

theorem step_116 : checkStep 3 original boundedTrace 116 = true := by
  unfold checkStep
  rw [packed_116]
  decide +kernel

private def chunkData117 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x404000002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xdddd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_117_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) 0 = chunkData117.getD 0 zero := by
  decide +kernel

private theorem chunk_117_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) 1 = chunkData117.getD 1 zero := by
  decide +kernel

private theorem chunk_117_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) 2 = chunkData117.getD 2 zero := by
  decide +kernel

private theorem chunk_117_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) 3 = chunkData117.getD 3 zero := by
  decide +kernel

private theorem chunk_117_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) 4 = chunkData117.getD 4 zero := by
  decide +kernel

private theorem chunk_117_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) 5 = chunkData117.getD 5 zero := by
  decide +kernel

private theorem chunks_117 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) b = chunkData117.getD b.val zero := by
  fin_cases b
  · exact chunk_117_0
  · exact chunk_117_1
  · exact chunk_117_2
  · exact chunk_117_3
  · exact chunk_117_4
  · exact chunk_117_5

theorem packed_117 : pack 3 (original 117) = packedSource 117 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 117)) = packedSource 117
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 117) = (fun b => chunkData117.getD b.val zero) from funext chunks_117]
  decide +kernel

theorem step_117 : checkStep 3 original boundedTrace 117 = true := by
  unfold checkStep
  rw [packed_117]
  decide +kernel

private def chunkData118 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x404006060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_118_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) 0 = chunkData118.getD 0 zero := by
  decide +kernel

private theorem chunk_118_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) 1 = chunkData118.getD 1 zero := by
  decide +kernel

private theorem chunk_118_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) 2 = chunkData118.getD 2 zero := by
  decide +kernel

private theorem chunk_118_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) 3 = chunkData118.getD 3 zero := by
  decide +kernel

private theorem chunk_118_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) 4 = chunkData118.getD 4 zero := by
  decide +kernel

private theorem chunk_118_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) 5 = chunkData118.getD 5 zero := by
  decide +kernel

private theorem chunks_118 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) b = chunkData118.getD b.val zero := by
  fin_cases b
  · exact chunk_118_0
  · exact chunk_118_1
  · exact chunk_118_2
  · exact chunk_118_3
  · exact chunk_118_4
  · exact chunk_118_5

theorem packed_118 : pack 3 (original 118) = packedSource 118 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 118)) = packedSource 118
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 118) = (fun b => chunkData118.getD b.val zero) from funext chunks_118]
  decide +kernel

theorem step_118 : checkStep 3 original boundedTrace 118 = true := by
  unfold checkStep
  rw [packed_118]
  decide +kernel

private def chunkData119 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x5000000222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x500000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_119_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) 0 = chunkData119.getD 0 zero := by
  decide +kernel

private theorem chunk_119_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) 1 = chunkData119.getD 1 zero := by
  decide +kernel

private theorem chunk_119_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) 2 = chunkData119.getD 2 zero := by
  decide +kernel

private theorem chunk_119_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) 3 = chunkData119.getD 3 zero := by
  decide +kernel

private theorem chunk_119_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) 4 = chunkData119.getD 4 zero := by
  decide +kernel

private theorem chunk_119_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) 5 = chunkData119.getD 5 zero := by
  decide +kernel

private theorem chunks_119 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) b = chunkData119.getD b.val zero := by
  fin_cases b
  · exact chunk_119_0
  · exact chunk_119_1
  · exact chunk_119_2
  · exact chunk_119_3
  · exact chunk_119_4
  · exact chunk_119_5

theorem packed_119 : pack 3 (original 119) = packedSource 119 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 119)) = packedSource 119
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 119) = (fun b => chunkData119.getD b.val zero) from funext chunks_119]
  decide +kernel

theorem step_119 : checkStep 3 original boundedTrace 119 = true := by
  unfold checkStep
  rw [packed_119]
  decide +kernel

theorem checkpoint_14 : runRows 3 2304 sourceNat (List.range' 112 8) (state 112) = state 120 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
