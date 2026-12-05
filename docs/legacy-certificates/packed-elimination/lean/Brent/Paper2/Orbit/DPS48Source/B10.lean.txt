import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData80 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0xcc8800100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x114400460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_80_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) 0 = chunkData80.getD 0 zero := by
  decide +kernel

private theorem chunk_80_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) 1 = chunkData80.getD 1 zero := by
  decide +kernel

private theorem chunk_80_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) 2 = chunkData80.getD 2 zero := by
  decide +kernel

private theorem chunk_80_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) 3 = chunkData80.getD 3 zero := by
  decide +kernel

private theorem chunk_80_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) 4 = chunkData80.getD 4 zero := by
  decide +kernel

private theorem chunk_80_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) 5 = chunkData80.getD 5 zero := by
  decide +kernel

private theorem chunks_80 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) b = chunkData80.getD b.val zero := by
  fin_cases b
  · exact chunk_80_0
  · exact chunk_80_1
  · exact chunk_80_2
  · exact chunk_80_3
  · exact chunk_80_4
  · exact chunk_80_5

theorem packed_80 : pack 3 (original 80) = packedSource 80 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 80)) = packedSource 80
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 80) = (fun b => chunkData80.getD b.val zero) from funext chunks_80]
  decide +kernel

theorem step_80 : checkStep 3 original boundedTrace 80 = true := by
  unfold checkStep
  rw [packed_80]
  decide +kernel

private def chunkData81 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x20900000ee11000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x9020000011ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_81_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) 0 = chunkData81.getD 0 zero := by
  decide +kernel

private theorem chunk_81_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) 1 = chunkData81.getD 1 zero := by
  decide +kernel

private theorem chunk_81_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) 2 = chunkData81.getD 2 zero := by
  decide +kernel

private theorem chunk_81_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) 3 = chunkData81.getD 3 zero := by
  decide +kernel

private theorem chunk_81_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) 4 = chunkData81.getD 4 zero := by
  decide +kernel

private theorem chunk_81_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) 5 = chunkData81.getD 5 zero := by
  decide +kernel

private theorem chunks_81 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) b = chunkData81.getD b.val zero := by
  fin_cases b
  · exact chunk_81_0
  · exact chunk_81_1
  · exact chunk_81_2
  · exact chunk_81_3
  · exact chunk_81_4
  · exact chunk_81_5

theorem packed_81 : pack 3 (original 81) = packedSource 81 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 81)) = packedSource 81
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 81) = (fun b => chunkData81.getD b.val zero) from funext chunks_81]
  decide +kernel

theorem step_81 : checkStep 3 original boundedTrace 81 = true := by
  unfold checkStep
  rw [packed_81]
  decide +kernel

private def chunkData82 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x209010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x902040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_82_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) 0 = chunkData82.getD 0 zero := by
  decide +kernel

private theorem chunk_82_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) 1 = chunkData82.getD 1 zero := by
  decide +kernel

private theorem chunk_82_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) 2 = chunkData82.getD 2 zero := by
  decide +kernel

private theorem chunk_82_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) 3 = chunkData82.getD 3 zero := by
  decide +kernel

private theorem chunk_82_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) 4 = chunkData82.getD 4 zero := by
  decide +kernel

private theorem chunk_82_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) 5 = chunkData82.getD 5 zero := by
  decide +kernel

private theorem chunks_82 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) b = chunkData82.getD b.val zero := by
  fin_cases b
  · exact chunk_82_0
  · exact chunk_82_1
  · exact chunk_82_2
  · exact chunk_82_3
  · exact chunk_82_4
  · exact chunk_82_5

theorem packed_82 : pack 3 (original 82) = packedSource 82 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 82)) = packedSource 82
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 82) = (fun b => chunkData82.getD b.val zero) from funext chunks_82]
  decide +kernel

theorem step_82 : checkStep 3 original boundedTrace 82 = true := by
  unfold checkStep
  rw [packed_82]
  decide +kernel

private def chunkData83 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x18e400004a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xe4180000104a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_83_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) 0 = chunkData83.getD 0 zero := by
  decide +kernel

private theorem chunk_83_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) 1 = chunkData83.getD 1 zero := by
  decide +kernel

private theorem chunk_83_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) 2 = chunkData83.getD 2 zero := by
  decide +kernel

private theorem chunk_83_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) 3 = chunkData83.getD 3 zero := by
  decide +kernel

private theorem chunk_83_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) 4 = chunkData83.getD 4 zero := by
  decide +kernel

private theorem chunk_83_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) 5 = chunkData83.getD 5 zero := by
  decide +kernel

private theorem chunks_83 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) b = chunkData83.getD b.val zero := by
  fin_cases b
  · exact chunk_83_0
  · exact chunk_83_1
  · exact chunk_83_2
  · exact chunk_83_3
  · exact chunk_83_4
  · exact chunk_83_5

theorem packed_83 : pack 3 (original 83) = packedSource 83 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 83)) = packedSource 83
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 83) = (fun b => chunkData83.getD b.val zero) from funext chunks_83]
  decide +kernel

theorem step_83 : checkStep 3 original boundedTrace 83 = true := by
  unfold checkStep
  rw [packed_83]
  decide +kernel

private def chunkData84 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x18e4beb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xe418414e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_84_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) 0 = chunkData84.getD 0 zero := by
  decide +kernel

private theorem chunk_84_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) 1 = chunkData84.getD 1 zero := by
  decide +kernel

private theorem chunk_84_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) 2 = chunkData84.getD 2 zero := by
  decide +kernel

private theorem chunk_84_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) 3 = chunkData84.getD 3 zero := by
  decide +kernel

private theorem chunk_84_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) 4 = chunkData84.getD 4 zero := by
  decide +kernel

private theorem chunk_84_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) 5 = chunkData84.getD 5 zero := by
  decide +kernel

private theorem chunks_84 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) b = chunkData84.getD b.val zero := by
  fin_cases b
  · exact chunk_84_0
  · exact chunk_84_1
  · exact chunk_84_2
  · exact chunk_84_3
  · exact chunk_84_4
  · exact chunk_84_5

theorem packed_84 : pack 3 (original 84) = packedSource 84 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 84)) = packedSource 84
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 84) = (fun b => chunkData84.getD b.val zero) from funext chunks_84]
  decide +kernel

theorem step_84 : checkStep 3 original boundedTrace 84 = true := by
  unfold checkStep
  rw [packed_84]
  decide +kernel

private def chunkData85 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x4000022dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4000000dd22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_85_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) 0 = chunkData85.getD 0 zero := by
  decide +kernel

private theorem chunk_85_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) 1 = chunkData85.getD 1 zero := by
  decide +kernel

private theorem chunk_85_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) 2 = chunkData85.getD 2 zero := by
  decide +kernel

private theorem chunk_85_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) 3 = chunkData85.getD 3 zero := by
  decide +kernel

private theorem chunk_85_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) 4 = chunkData85.getD 4 zero := by
  decide +kernel

private theorem chunk_85_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) 5 = chunkData85.getD 5 zero := by
  decide +kernel

private theorem chunks_85 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) b = chunkData85.getD b.val zero := by
  fin_cases b
  · exact chunk_85_0
  · exact chunk_85_1
  · exact chunk_85_2
  · exact chunk_85_3
  · exact chunk_85_4
  · exact chunk_85_5

theorem packed_85 : pack 3 (original 85) = packedSource 85 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 85)) = packedSource 85
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 85) = (fun b => chunkData85.getD b.val zero) from funext chunks_85]
  decide +kernel

theorem step_85 : checkStep 3 original boundedTrace 85 = true := by
  unfold checkStep
  rw [packed_85]
  decide +kernel

private def chunkData86 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x410400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x40040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_86_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) 0 = chunkData86.getD 0 zero := by
  decide +kernel

private theorem chunk_86_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) 1 = chunkData86.getD 1 zero := by
  decide +kernel

private theorem chunk_86_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) 2 = chunkData86.getD 2 zero := by
  decide +kernel

private theorem chunk_86_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) 3 = chunkData86.getD 3 zero := by
  decide +kernel

private theorem chunk_86_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) 4 = chunkData86.getD 4 zero := by
  decide +kernel

private theorem chunk_86_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) 5 = chunkData86.getD 5 zero := by
  decide +kernel

private theorem chunks_86 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) b = chunkData86.getD b.val zero := by
  fin_cases b
  · exact chunk_86_0
  · exact chunk_86_1
  · exact chunk_86_2
  · exact chunk_86_3
  · exact chunk_86_4
  · exact chunk_86_5

theorem packed_86 : pack 3 (original 86) = packedSource 86 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 86)) = packedSource 86
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 86) = (fun b => chunkData86.getD b.val zero) from funext chunks_86]
  decide +kernel

theorem step_86 : checkStep 3 original boundedTrace 86 = true := by
  unfold checkStep
  rw [packed_86]
  decide +kernel

private def chunkData87 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x420000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x240000004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_87_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) 0 = chunkData87.getD 0 zero := by
  decide +kernel

private theorem chunk_87_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) 1 = chunkData87.getD 1 zero := by
  decide +kernel

private theorem chunk_87_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) 2 = chunkData87.getD 2 zero := by
  decide +kernel

private theorem chunk_87_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) 3 = chunkData87.getD 3 zero := by
  decide +kernel

private theorem chunk_87_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) 4 = chunkData87.getD 4 zero := by
  decide +kernel

private theorem chunk_87_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) 5 = chunkData87.getD 5 zero := by
  decide +kernel

private theorem chunks_87 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) b = chunkData87.getD b.val zero := by
  fin_cases b
  · exact chunk_87_0
  · exact chunk_87_1
  · exact chunk_87_2
  · exact chunk_87_3
  · exact chunk_87_4
  · exact chunk_87_5

theorem packed_87 : pack 3 (original 87) = packedSource 87 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 87)) = packedSource 87
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 87) = (fun b => chunkData87.getD b.val zero) from funext chunks_87]
  decide +kernel

theorem step_87 : checkStep 3 original boundedTrace 87 = true := by
  unfold checkStep
  rw [packed_87]
  decide +kernel

theorem checkpoint_10 : runRows 3 2304 sourceNat (List.range' 80 8) (state 80) = state 88 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
