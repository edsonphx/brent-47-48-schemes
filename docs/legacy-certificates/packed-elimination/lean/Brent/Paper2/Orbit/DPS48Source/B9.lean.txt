import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData72 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x4040c010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x202010c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_72_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) 0 = chunkData72.getD 0 zero := by
  decide +kernel

private theorem chunk_72_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) 1 = chunkData72.getD 1 zero := by
  decide +kernel

private theorem chunk_72_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) 2 = chunkData72.getD 2 zero := by
  decide +kernel

private theorem chunk_72_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) 3 = chunkData72.getD 3 zero := by
  decide +kernel

private theorem chunk_72_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) 4 = chunkData72.getD 4 zero := by
  decide +kernel

private theorem chunk_72_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) 5 = chunkData72.getD 5 zero := by
  decide +kernel

private theorem chunks_72 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) b = chunkData72.getD b.val zero := by
  fin_cases b
  · exact chunk_72_0
  · exact chunk_72_1
  · exact chunk_72_2
  · exact chunk_72_3
  · exact chunk_72_4
  · exact chunk_72_5

theorem packed_72 : pack 3 (original 72) = packedSource 72 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 72)) = packedSource 72
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 72) = (fun b => chunkData72.getD b.val zero) from funext chunks_72]
  decide +kernel

theorem step_72 : checkStep 3 original boundedTrace 72 = true := by
  unfold checkStep
  rw [packed_72]
  decide +kernel

private def chunkData73 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x4400004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2200000044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_73_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) 0 = chunkData73.getD 0 zero := by
  decide +kernel

private theorem chunk_73_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) 1 = chunkData73.getD 1 zero := by
  decide +kernel

private theorem chunk_73_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) 2 = chunkData73.getD 2 zero := by
  decide +kernel

private theorem chunk_73_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) 3 = chunkData73.getD 3 zero := by
  decide +kernel

private theorem chunk_73_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) 4 = chunkData73.getD 4 zero := by
  decide +kernel

private theorem chunk_73_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) 5 = chunkData73.getD 5 zero := by
  decide +kernel

private theorem chunks_73 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) b = chunkData73.getD b.val zero := by
  fin_cases b
  · exact chunk_73_0
  · exact chunk_73_1
  · exact chunk_73_2
  · exact chunk_73_3
  · exact chunk_73_4
  · exact chunk_73_5

theorem packed_73 : pack 3 (original 73) = packedSource 73 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 73)) = packedSource 73
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 73) = (fun b => chunkData73.getD b.val zero) from funext chunks_73]
  decide +kernel

theorem step_73 : checkStep 3 original boundedTrace 73 = true := by
  unfold checkStep
  rw [packed_73]
  decide +kernel

private def chunkData74 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x4441000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2214000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_74_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) 0 = chunkData74.getD 0 zero := by
  decide +kernel

private theorem chunk_74_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) 1 = chunkData74.getD 1 zero := by
  decide +kernel

private theorem chunk_74_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) 2 = chunkData74.getD 2 zero := by
  decide +kernel

private theorem chunk_74_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) 3 = chunkData74.getD 3 zero := by
  decide +kernel

private theorem chunk_74_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) 4 = chunkData74.getD 4 zero := by
  decide +kernel

private theorem chunk_74_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) 5 = chunkData74.getD 5 zero := by
  decide +kernel

private theorem chunks_74 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) b = chunkData74.getD b.val zero := by
  fin_cases b
  · exact chunk_74_0
  · exact chunk_74_1
  · exact chunk_74_2
  · exact chunk_74_3
  · exact chunk_74_4
  · exact chunk_74_5

theorem packed_74 : pack 3 (original 74) = packedSource 74 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 74)) = packedSource 74
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 74) = (fun b => chunkData74.getD b.val zero) from funext chunks_74]
  decide +kernel

theorem step_74 : checkStep 3 original boundedTrace 74 = true := by
  unfold checkStep
  rw [packed_74]
  decide +kernel

private def chunkData75 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x424d00001015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xbdb200004540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_75_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) 0 = chunkData75.getD 0 zero := by
  decide +kernel

private theorem chunk_75_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) 1 = chunkData75.getD 1 zero := by
  decide +kernel

private theorem chunk_75_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) 2 = chunkData75.getD 2 zero := by
  decide +kernel

private theorem chunk_75_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) 3 = chunkData75.getD 3 zero := by
  decide +kernel

private theorem chunk_75_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) 4 = chunkData75.getD 4 zero := by
  decide +kernel

private theorem chunk_75_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) 5 = chunkData75.getD 5 zero := by
  decide +kernel

private theorem chunks_75 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) b = chunkData75.getD b.val zero := by
  fin_cases b
  · exact chunk_75_0
  · exact chunk_75_1
  · exact chunk_75_2
  · exact chunk_75_3
  · exact chunk_75_4
  · exact chunk_75_5

theorem packed_75 : pack 3 (original 75) = packedSource 75 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 75)) = packedSource 75
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 75) = (fun b => chunkData75.getD b.val zero) from funext chunks_75]
  decide +kernel

theorem step_75 : checkStep 3 original boundedTrace 75 = true := by
  unfold checkStep
  rw [packed_75]
  decide +kernel

private def chunkData76 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x424d00020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xbdb201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_76_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) 0 = chunkData76.getD 0 zero := by
  decide +kernel

private theorem chunk_76_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) 1 = chunkData76.getD 1 zero := by
  decide +kernel

private theorem chunk_76_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) 2 = chunkData76.getD 2 zero := by
  decide +kernel

private theorem chunk_76_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) 3 = chunkData76.getD 3 zero := by
  decide +kernel

private theorem chunk_76_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) 4 = chunkData76.getD 4 zero := by
  decide +kernel

private theorem chunk_76_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) 5 = chunkData76.getD 5 zero := by
  decide +kernel

private theorem chunks_76 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) b = chunkData76.getD b.val zero := by
  fin_cases b
  · exact chunk_76_0
  · exact chunk_76_1
  · exact chunk_76_2
  · exact chunk_76_3
  · exact chunk_76_4
  · exact chunk_76_5

theorem packed_76 : pack 3 (original 76) = packedSource 76 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 76)) = packedSource 76
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 76) = (fun b => chunkData76.getD b.val zero) from funext chunks_76]
  decide +kernel

theorem step_76 : checkStep 3 original boundedTrace 76 = true := by
  unfold checkStep
  rw [packed_76]
  decide +kernel

private def chunkData77 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x5050000b4b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20200004b4b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_77_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) 0 = chunkData77.getD 0 zero := by
  decide +kernel

private theorem chunk_77_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) 1 = chunkData77.getD 1 zero := by
  decide +kernel

private theorem chunk_77_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) 2 = chunkData77.getD 2 zero := by
  decide +kernel

private theorem chunk_77_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) 3 = chunkData77.getD 3 zero := by
  decide +kernel

private theorem chunk_77_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) 4 = chunkData77.getD 4 zero := by
  decide +kernel

private theorem chunk_77_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) 5 = chunkData77.getD 5 zero := by
  decide +kernel

private theorem chunks_77 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) b = chunkData77.getD b.val zero := by
  fin_cases b
  · exact chunk_77_0
  · exact chunk_77_1
  · exact chunk_77_2
  · exact chunk_77_3
  · exact chunk_77_4
  · exact chunk_77_5

theorem packed_77 : pack 3 (original 77) = packedSource 77 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 77)) = packedSource 77
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 77) = (fun b => chunkData77.getD b.val zero) from funext chunks_77]
  decide +kernel

theorem step_77 : checkStep 3 original boundedTrace 77 = true := by
  unfold checkStep
  rw [packed_77]
  decide +kernel

private def chunkData78 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x50508010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x20201080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_78_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) 0 = chunkData78.getD 0 zero := by
  decide +kernel

private theorem chunk_78_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) 1 = chunkData78.getD 1 zero := by
  decide +kernel

private theorem chunk_78_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) 2 = chunkData78.getD 2 zero := by
  decide +kernel

private theorem chunk_78_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) 3 = chunkData78.getD 3 zero := by
  decide +kernel

private theorem chunk_78_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) 4 = chunkData78.getD 4 zero := by
  decide +kernel

private theorem chunk_78_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) 5 = chunkData78.getD 5 zero := by
  decide +kernel

private theorem chunks_78 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) b = chunkData78.getD b.val zero := by
  fin_cases b
  · exact chunk_78_0
  · exact chunk_78_1
  · exact chunk_78_2
  · exact chunk_78_3
  · exact chunk_78_4
  · exact chunk_78_5

theorem packed_78 : pack 3 (original 78) = packedSource 78 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 78)) = packedSource 78
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 78) = (fun b => chunkData78.getD b.val zero) from funext chunks_78]
  decide +kernel

theorem step_78 : checkStep 3 original boundedTrace 78 = true := by
  unfold checkStep
  rw [packed_78]
  decide +kernel

private def chunkData79 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0xcc8800001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x114400002233000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_79_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) 0 = chunkData79.getD 0 zero := by
  decide +kernel

private theorem chunk_79_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) 1 = chunkData79.getD 1 zero := by
  decide +kernel

private theorem chunk_79_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) 2 = chunkData79.getD 2 zero := by
  decide +kernel

private theorem chunk_79_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) 3 = chunkData79.getD 3 zero := by
  decide +kernel

private theorem chunk_79_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) 4 = chunkData79.getD 4 zero := by
  decide +kernel

private theorem chunk_79_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) 5 = chunkData79.getD 5 zero := by
  decide +kernel

private theorem chunks_79 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) b = chunkData79.getD b.val zero := by
  fin_cases b
  · exact chunk_79_0
  · exact chunk_79_1
  · exact chunk_79_2
  · exact chunk_79_3
  · exact chunk_79_4
  · exact chunk_79_5

theorem packed_79 : pack 3 (original 79) = packedSource 79 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 79)) = packedSource 79
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 79) = (fun b => chunkData79.getD b.val zero) from funext chunks_79]
  decide +kernel

theorem step_79 : checkStep 3 original boundedTrace 79 = true := by
  unfold checkStep
  rw [packed_79]
  decide +kernel

theorem checkpoint_9 : runRows 3 2304 sourceNat (List.range' 72 8) (state 72) = state 80 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
