import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData88 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x4200aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_88_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) 0 = chunkData88.getD 0 zero := by
  decide +kernel

private theorem chunk_88_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) 1 = chunkData88.getD 1 zero := by
  decide +kernel

private theorem chunk_88_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) 2 = chunkData88.getD 2 zero := by
  decide +kernel

private theorem chunk_88_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) 3 = chunkData88.getD 3 zero := by
  decide +kernel

private theorem chunk_88_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) 4 = chunkData88.getD 4 zero := by
  decide +kernel

private theorem chunk_88_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) 5 = chunkData88.getD 5 zero := by
  decide +kernel

private theorem chunks_88 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) b = chunkData88.getD b.val zero := by
  fin_cases b
  · exact chunk_88_0
  · exact chunk_88_1
  · exact chunk_88_2
  · exact chunk_88_3
  · exact chunk_88_4
  · exact chunk_88_5

theorem packed_88 : pack 3 (original 88) = packedSource 88 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 88)) = packedSource 88
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 88) = (fun b => chunkData88.getD b.val zero) from funext chunks_88]
  decide +kernel

theorem step_88 : checkStep 3 original boundedTrace 88 = true := by
  unfold checkStep
  rw [packed_88]
  decide +kernel

private def chunkData89 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0xc8c800002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x40400008585000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_89_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) 0 = chunkData89.getD 0 zero := by
  decide +kernel

private theorem chunk_89_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) 1 = chunkData89.getD 1 zero := by
  decide +kernel

private theorem chunk_89_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) 2 = chunkData89.getD 2 zero := by
  decide +kernel

private theorem chunk_89_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) 3 = chunkData89.getD 3 zero := by
  decide +kernel

private theorem chunk_89_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) 4 = chunkData89.getD 4 zero := by
  decide +kernel

private theorem chunk_89_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) 5 = chunkData89.getD 5 zero := by
  decide +kernel

private theorem chunks_89 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) b = chunkData89.getD b.val zero := by
  fin_cases b
  · exact chunk_89_0
  · exact chunk_89_1
  · exact chunk_89_2
  · exact chunk_89_3
  · exact chunk_89_4
  · exact chunk_89_5

theorem packed_89 : pack 3 (original 89) = packedSource 89 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 89)) = packedSource 89
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 89) = (fun b => chunkData89.getD b.val zero) from funext chunks_89]
  decide +kernel

theorem step_89 : checkStep 3 original boundedTrace 89 = true := by
  unfold checkStep
  rw [packed_89]
  decide +kernel

private def chunkData90 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0xc8c817e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x404e8180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_90_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) 0 = chunkData90.getD 0 zero := by
  decide +kernel

private theorem chunk_90_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) 1 = chunkData90.getD 1 zero := by
  decide +kernel

private theorem chunk_90_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) 2 = chunkData90.getD 2 zero := by
  decide +kernel

private theorem chunk_90_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) 3 = chunkData90.getD 3 zero := by
  decide +kernel

private theorem chunk_90_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) 4 = chunkData90.getD 4 zero := by
  decide +kernel

private theorem chunk_90_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) 5 = chunkData90.getD 5 zero := by
  decide +kernel

private theorem chunks_90 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) b = chunkData90.getD b.val zero := by
  fin_cases b
  · exact chunk_90_0
  · exact chunk_90_1
  · exact chunk_90_2
  · exact chunk_90_3
  · exact chunk_90_4
  · exact chunk_90_5

theorem packed_90 : pack 3 (original 90) = packedSource 90 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 90)) = packedSource 90
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 90) = (fun b => chunkData90.getD b.val zero) from funext chunks_90]
  decide +kernel

theorem step_90 : checkStep 3 original boundedTrace 90 = true := by
  unfold checkStep
  rw [packed_90]
  decide +kernel

private def chunkData91 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x802000008808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x208000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_91_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) 0 = chunkData91.getD 0 zero := by
  decide +kernel

private theorem chunk_91_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) 1 = chunkData91.getD 1 zero := by
  decide +kernel

private theorem chunk_91_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) 2 = chunkData91.getD 2 zero := by
  decide +kernel

private theorem chunk_91_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) 3 = chunkData91.getD 3 zero := by
  decide +kernel

private theorem chunk_91_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) 4 = chunkData91.getD 4 zero := by
  decide +kernel

private theorem chunk_91_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) 5 = chunkData91.getD 5 zero := by
  decide +kernel

private theorem chunks_91 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) b = chunkData91.getD b.val zero := by
  fin_cases b
  · exact chunk_91_0
  · exact chunk_91_1
  · exact chunk_91_2
  · exact chunk_91_3
  · exact chunk_91_4
  · exact chunk_91_5

theorem packed_91 : pack 3 (original 91) = packedSource 91 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 91)) = packedSource 91
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 91) = (fun b => chunkData91.getD b.val zero) from funext chunks_91]
  decide +kernel

theorem step_91 : checkStep 3 original boundedTrace 91 = true := by
  unfold checkStep
  rw [packed_91]
  decide +kernel

private def chunkData92 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x8020c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x208010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_92_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) 0 = chunkData92.getD 0 zero := by
  decide +kernel

private theorem chunk_92_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) 1 = chunkData92.getD 1 zero := by
  decide +kernel

private theorem chunk_92_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) 2 = chunkData92.getD 2 zero := by
  decide +kernel

private theorem chunk_92_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) 3 = chunkData92.getD 3 zero := by
  decide +kernel

private theorem chunk_92_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) 4 = chunkData92.getD 4 zero := by
  decide +kernel

private theorem chunk_92_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) 5 = chunkData92.getD 5 zero := by
  decide +kernel

private theorem chunks_92 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) b = chunkData92.getD b.val zero := by
  fin_cases b
  · exact chunk_92_0
  · exact chunk_92_1
  · exact chunk_92_2
  · exact chunk_92_3
  · exact chunk_92_4
  · exact chunk_92_5

theorem packed_92 : pack 3 (original 92) = packedSource 92 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 92)) = packedSource 92
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 92) = (fun b => chunkData92.getD b.val zero) from funext chunks_92]
  decide +kernel

theorem step_92 : checkStep 3 original boundedTrace 92 = true := by
  unfold checkStep
  rw [packed_92]
  decide +kernel

private def chunkData93 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x40000022d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x40000dd2d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_93_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) 0 = chunkData93.getD 0 zero := by
  decide +kernel

private theorem chunk_93_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) 1 = chunkData93.getD 1 zero := by
  decide +kernel

private theorem chunk_93_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) 2 = chunkData93.getD 2 zero := by
  decide +kernel

private theorem chunk_93_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) 3 = chunkData93.getD 3 zero := by
  decide +kernel

private theorem chunk_93_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) 4 = chunkData93.getD 4 zero := by
  decide +kernel

private theorem chunk_93_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) 5 = chunkData93.getD 5 zero := by
  decide +kernel

private theorem chunks_93 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) b = chunkData93.getD b.val zero := by
  fin_cases b
  · exact chunk_93_0
  · exact chunk_93_1
  · exact chunk_93_2
  · exact chunk_93_3
  · exact chunk_93_4
  · exact chunk_93_5

theorem packed_93 : pack 3 (original 93) = packedSource 93 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 93)) = packedSource 93
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 93) = (fun b => chunkData93.getD b.val zero) from funext chunks_93]
  decide +kernel

theorem step_93 : checkStep 3 original boundedTrace 93 = true := by
  unfold checkStep
  rw [packed_93]
  decide +kernel

private def chunkData94 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x4000c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_94_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) 0 = chunkData94.getD 0 zero := by
  decide +kernel

private theorem chunk_94_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) 1 = chunkData94.getD 1 zero := by
  decide +kernel

private theorem chunk_94_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) 2 = chunkData94.getD 2 zero := by
  decide +kernel

private theorem chunk_94_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) 3 = chunkData94.getD 3 zero := by
  decide +kernel

private theorem chunk_94_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) 4 = chunkData94.getD 4 zero := by
  decide +kernel

private theorem chunk_94_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) 5 = chunkData94.getD 5 zero := by
  decide +kernel

private theorem chunks_94 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) b = chunkData94.getD b.val zero := by
  fin_cases b
  · exact chunk_94_0
  · exact chunk_94_1
  · exact chunk_94_2
  · exact chunk_94_3
  · exact chunk_94_4
  · exact chunk_94_5

theorem packed_94 : pack 3 (original 94) = packedSource 94 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 94)) = packedSource 94
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 94) = (fun b => chunkData94.getD b.val zero) from funext chunks_94]
  decide +kernel

theorem step_94 : checkStep 3 original boundedTrace 94 = true := by
  unfold checkStep
  rw [packed_94]
  decide +kernel

private def chunkData95 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x552d00008830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xaad200004403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_95_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) 0 = chunkData95.getD 0 zero := by
  decide +kernel

private theorem chunk_95_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) 1 = chunkData95.getD 1 zero := by
  decide +kernel

private theorem chunk_95_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) 2 = chunkData95.getD 2 zero := by
  decide +kernel

private theorem chunk_95_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) 3 = chunkData95.getD 3 zero := by
  decide +kernel

private theorem chunk_95_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) 4 = chunkData95.getD 4 zero := by
  decide +kernel

private theorem chunk_95_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) 5 = chunkData95.getD 5 zero := by
  decide +kernel

private theorem chunks_95 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) b = chunkData95.getD b.val zero := by
  fin_cases b
  · exact chunk_95_0
  · exact chunk_95_1
  · exact chunk_95_2
  · exact chunk_95_3
  · exact chunk_95_4
  · exact chunk_95_5

theorem packed_95 : pack 3 (original 95) = packedSource 95 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 95)) = packedSource 95
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 95) = (fun b => chunkData95.getD b.val zero) from funext chunks_95]
  decide +kernel

theorem step_95 : checkStep 3 original boundedTrace 95 = true := by
  unfold checkStep
  rw [packed_95]
  decide +kernel

theorem checkpoint_11 : runRows 3 2304 sourceNat (List.range' 88 8) (state 88) = state 96 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
