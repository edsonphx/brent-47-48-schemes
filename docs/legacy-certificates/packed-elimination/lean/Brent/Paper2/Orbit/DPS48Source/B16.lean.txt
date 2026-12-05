import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData128 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x90900060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_128_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) 0 = chunkData128.getD 0 zero := by
  decide +kernel

private theorem chunk_128_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) 1 = chunkData128.getD 1 zero := by
  decide +kernel

private theorem chunk_128_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) 2 = chunkData128.getD 2 zero := by
  decide +kernel

private theorem chunk_128_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) 3 = chunkData128.getD 3 zero := by
  decide +kernel

private theorem chunk_128_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) 4 = chunkData128.getD 4 zero := by
  decide +kernel

private theorem chunk_128_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) 5 = chunkData128.getD 5 zero := by
  decide +kernel

private theorem chunks_128 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) b = chunkData128.getD b.val zero := by
  fin_cases b
  · exact chunk_128_0
  · exact chunk_128_1
  · exact chunk_128_2
  · exact chunk_128_3
  · exact chunk_128_4
  · exact chunk_128_5

theorem packed_128 : pack 3 (original 128) = packedSource 128 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 128)) = packedSource 128
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 128) = (fun b => chunkData128.getD b.val zero) from funext chunks_128]
  decide +kernel

theorem step_128 : checkStep 3 original boundedTrace 128 = true := by
  unfold checkStep
  rw [packed_128]
  decide +kernel

private def chunkData129 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x280000008080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x820000000808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_129_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) 0 = chunkData129.getD 0 zero := by
  decide +kernel

private theorem chunk_129_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) 1 = chunkData129.getD 1 zero := by
  decide +kernel

private theorem chunk_129_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) 2 = chunkData129.getD 2 zero := by
  decide +kernel

private theorem chunk_129_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) 3 = chunkData129.getD 3 zero := by
  decide +kernel

private theorem chunk_129_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) 4 = chunkData129.getD 4 zero := by
  decide +kernel

private theorem chunk_129_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) 5 = chunkData129.getD 5 zero := by
  decide +kernel

private theorem chunks_129 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) b = chunkData129.getD b.val zero := by
  fin_cases b
  · exact chunk_129_0
  · exact chunk_129_1
  · exact chunk_129_2
  · exact chunk_129_3
  · exact chunk_129_4
  · exact chunk_129_5

theorem packed_129 : pack 3 (original 129) = packedSource 129 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 129)) = packedSource 129
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 129) = (fun b => chunkData129.getD b.val zero) from funext chunks_129]
  decide +kernel

theorem step_129 : checkStep 3 original boundedTrace 129 = true := by
  unfold checkStep
  rw [packed_129]
  decide +kernel

private def chunkData130 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x280011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x820088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_130_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) 0 = chunkData130.getD 0 zero := by
  decide +kernel

private theorem chunk_130_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) 1 = chunkData130.getD 1 zero := by
  decide +kernel

private theorem chunk_130_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) 2 = chunkData130.getD 2 zero := by
  decide +kernel

private theorem chunk_130_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) 3 = chunkData130.getD 3 zero := by
  decide +kernel

private theorem chunk_130_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) 4 = chunkData130.getD 4 zero := by
  decide +kernel

private theorem chunk_130_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) 5 = chunkData130.getD 5 zero := by
  decide +kernel

private theorem chunks_130 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) b = chunkData130.getD b.val zero := by
  fin_cases b
  · exact chunk_130_0
  · exact chunk_130_1
  · exact chunk_130_2
  · exact chunk_130_3
  · exact chunk_130_4
  · exact chunk_130_5

theorem packed_130 : pack 3 (original 130) = packedSource 130 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 130)) = packedSource 130
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 130) = (fun b => chunkData130.getD b.val zero) from funext chunks_130]
  decide +kernel

theorem step_130 : checkStep 3 original boundedTrace 130 = true := by
  unfold checkStep
  rw [packed_130]
  decide +kernel

private def chunkData131 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x909000001011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_131_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) 0 = chunkData131.getD 0 zero := by
  decide +kernel

private theorem chunk_131_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) 1 = chunkData131.getD 1 zero := by
  decide +kernel

private theorem chunk_131_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) 2 = chunkData131.getD 2 zero := by
  decide +kernel

private theorem chunk_131_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) 3 = chunkData131.getD 3 zero := by
  decide +kernel

private theorem chunk_131_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) 4 = chunkData131.getD 4 zero := by
  decide +kernel

private theorem chunk_131_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) 5 = chunkData131.getD 5 zero := by
  decide +kernel

private theorem chunks_131 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) b = chunkData131.getD b.val zero := by
  fin_cases b
  · exact chunk_131_0
  · exact chunk_131_1
  · exact chunk_131_2
  · exact chunk_131_3
  · exact chunk_131_4
  · exact chunk_131_5

theorem packed_131 : pack 3 (original 131) = packedSource 131 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 131)) = packedSource 131
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 131) = (fun b => chunkData131.getD b.val zero) from funext chunks_131]
  decide +kernel

theorem step_131 : checkStep 3 original boundedTrace 131 = true := by
  unfold checkStep
  rw [packed_131]
  decide +kernel

private def chunkData132 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x909001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0⟩ : Row)]

private theorem chunk_132_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) 0 = chunkData132.getD 0 zero := by
  decide +kernel

private theorem chunk_132_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) 1 = chunkData132.getD 1 zero := by
  decide +kernel

private theorem chunk_132_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) 2 = chunkData132.getD 2 zero := by
  decide +kernel

private theorem chunk_132_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) 3 = chunkData132.getD 3 zero := by
  decide +kernel

private theorem chunk_132_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) 4 = chunkData132.getD 4 zero := by
  decide +kernel

private theorem chunk_132_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) 5 = chunkData132.getD 5 zero := by
  decide +kernel

private theorem chunks_132 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) b = chunkData132.getD b.val zero := by
  fin_cases b
  · exact chunk_132_0
  · exact chunk_132_1
  · exact chunk_132_2
  · exact chunk_132_3
  · exact chunk_132_4
  · exact chunk_132_5

theorem packed_132 : pack 3 (original 132) = packedSource 132 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 132)) = packedSource 132
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 132) = (fun b => chunkData132.getD b.val zero) from funext chunks_132]
  decide +kernel

theorem step_132 : checkStep 3 original boundedTrace 132 = true := by
  unfold checkStep
  rw [packed_132]
  decide +kernel

private def chunkData133 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x24d400004515000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xdb2b00001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_133_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) 0 = chunkData133.getD 0 zero := by
  decide +kernel

private theorem chunk_133_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) 1 = chunkData133.getD 1 zero := by
  decide +kernel

private theorem chunk_133_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) 2 = chunkData133.getD 2 zero := by
  decide +kernel

private theorem chunk_133_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) 3 = chunkData133.getD 3 zero := by
  decide +kernel

private theorem chunk_133_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) 4 = chunkData133.getD 4 zero := by
  decide +kernel

private theorem chunk_133_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) 5 = chunkData133.getD 5 zero := by
  decide +kernel

private theorem chunks_133 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) b = chunkData133.getD b.val zero := by
  fin_cases b
  · exact chunk_133_0
  · exact chunk_133_1
  · exact chunk_133_2
  · exact chunk_133_3
  · exact chunk_133_4
  · exact chunk_133_5

theorem packed_133 : pack 3 (original 133) = packedSource 133 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 133)) = packedSource 133
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 133) = (fun b => chunkData133.getD b.val zero) from funext chunks_133]
  decide +kernel

theorem step_133 : checkStep 3 original boundedTrace 133 = true := by
  unfold checkStep
  rw [packed_133]
  decide +kernel

private def chunkData134 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x24d40e010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xdb2b000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_134_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) 0 = chunkData134.getD 0 zero := by
  decide +kernel

private theorem chunk_134_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) 1 = chunkData134.getD 1 zero := by
  decide +kernel

private theorem chunk_134_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) 2 = chunkData134.getD 2 zero := by
  decide +kernel

private theorem chunk_134_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) 3 = chunkData134.getD 3 zero := by
  decide +kernel

private theorem chunk_134_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) 4 = chunkData134.getD 4 zero := by
  decide +kernel

private theorem chunk_134_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) 5 = chunkData134.getD 5 zero := by
  decide +kernel

private theorem chunks_134 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) b = chunkData134.getD b.val zero := by
  fin_cases b
  · exact chunk_134_0
  · exact chunk_134_1
  · exact chunk_134_2
  · exact chunk_134_3
  · exact chunk_134_4
  · exact chunk_134_5

theorem packed_134 : pack 3 (original 134) = packedSource 134 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 134)) = packedSource 134
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 134) = (fun b => chunkData134.getD b.val zero) from funext chunks_134]
  decide +kernel

theorem step_134 : checkStep 3 original boundedTrace 134 = true := by
  unfold checkStep
  rw [packed_134]
  decide +kernel

private def chunkData135 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x5500004b44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x220000b4bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row)]

private theorem chunk_135_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) 0 = chunkData135.getD 0 zero := by
  decide +kernel

private theorem chunk_135_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) 1 = chunkData135.getD 1 zero := by
  decide +kernel

private theorem chunk_135_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) 2 = chunkData135.getD 2 zero := by
  decide +kernel

private theorem chunk_135_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) 3 = chunkData135.getD 3 zero := by
  decide +kernel

private theorem chunk_135_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) 4 = chunkData135.getD 4 zero := by
  decide +kernel

private theorem chunk_135_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) 5 = chunkData135.getD 5 zero := by
  decide +kernel

private theorem chunks_135 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) b = chunkData135.getD b.val zero := by
  fin_cases b
  · exact chunk_135_0
  · exact chunk_135_1
  · exact chunk_135_2
  · exact chunk_135_3
  · exact chunk_135_4
  · exact chunk_135_5

theorem packed_135 : pack 3 (original 135) = packedSource 135 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 135)) = packedSource 135
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 135) = (fun b => chunkData135.getD b.val zero) from funext chunks_135]
  decide +kernel

theorem step_135 : checkStep 3 original boundedTrace 135 = true := by
  unfold checkStep
  rw [packed_135]
  decide +kernel

theorem checkpoint_16 : runRows 3 2304 sourceNat (List.range' 128 8) (state 128) = state 136 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
