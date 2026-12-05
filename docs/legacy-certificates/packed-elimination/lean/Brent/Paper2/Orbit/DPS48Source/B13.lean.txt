import Brent.Paper2.Orbit.DPS48SourceData

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def chunkData104 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x2900200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x9200020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_104_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) 0 = chunkData104.getD 0 zero := by
  decide +kernel

private theorem chunk_104_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) 1 = chunkData104.getD 1 zero := by
  decide +kernel

private theorem chunk_104_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) 2 = chunkData104.getD 2 zero := by
  decide +kernel

private theorem chunk_104_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) 3 = chunkData104.getD 3 zero := by
  decide +kernel

private theorem chunk_104_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) 4 = chunkData104.getD 4 zero := by
  decide +kernel

private theorem chunk_104_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) 5 = chunkData104.getD 5 zero := by
  decide +kernel

private theorem chunks_104 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) b = chunkData104.getD b.val zero := by
  fin_cases b
  · exact chunk_104_0
  · exact chunk_104_1
  · exact chunk_104_2
  · exact chunk_104_3
  · exact chunk_104_4
  · exact chunk_104_5

theorem packed_104 : pack 3 (original 104) = packedSource 104 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 104)) = packedSource 104
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 104) = (fun b => chunkData104.getD b.val zero) from funext chunks_104]
  decide +kernel

theorem step_104 : checkStep 3 original boundedTrace 104 = true := by
  unfold checkStep
  rw [packed_104]
  decide +kernel

private def chunkData105 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2200008888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_105_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) 0 = chunkData105.getD 0 zero := by
  decide +kernel

private theorem chunk_105_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) 1 = chunkData105.getD 1 zero := by
  decide +kernel

private theorem chunk_105_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) 2 = chunkData105.getD 2 zero := by
  decide +kernel

private theorem chunk_105_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) 3 = chunkData105.getD 3 zero := by
  decide +kernel

private theorem chunk_105_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) 4 = chunkData105.getD 4 zero := by
  decide +kernel

private theorem chunk_105_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) 5 = chunkData105.getD 5 zero := by
  decide +kernel

private theorem chunks_105 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) b = chunkData105.getD b.val zero := by
  fin_cases b
  · exact chunk_105_0
  · exact chunk_105_1
  · exact chunk_105_2
  · exact chunk_105_3
  · exact chunk_105_4
  · exact chunk_105_5

theorem packed_105 : pack 3 (original 105) = packedSource 105 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 105)) = packedSource 105
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 105) = (fun b => chunkData105.getD b.val zero) from funext chunks_105]
  decide +kernel

theorem step_105 : checkStep 3 original boundedTrace 105 = true := by
  unfold checkStep
  rw [packed_105]
  decide +kernel

private def chunkData106 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x8860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_106_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) 0 = chunkData106.getD 0 zero := by
  decide +kernel

private theorem chunk_106_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) 1 = chunkData106.getD 1 zero := by
  decide +kernel

private theorem chunk_106_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) 2 = chunkData106.getD 2 zero := by
  decide +kernel

private theorem chunk_106_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) 3 = chunkData106.getD 3 zero := by
  decide +kernel

private theorem chunk_106_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) 4 = chunkData106.getD 4 zero := by
  decide +kernel

private theorem chunk_106_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) 5 = chunkData106.getD 5 zero := by
  decide +kernel

private theorem chunks_106 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) b = chunkData106.getD b.val zero := by
  fin_cases b
  · exact chunk_106_0
  · exact chunk_106_1
  · exact chunk_106_2
  · exact chunk_106_3
  · exact chunk_106_4
  · exact chunk_106_5

theorem packed_106 : pack 3 (original 106) = packedSource 106 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 106)) = packedSource 106
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 106) = (fun b => chunkData106.getD b.val zero) from funext chunks_106]
  decide +kernel

theorem step_106 : checkStep 3 original boundedTrace 106 = true := by
  unfold checkStep
  rw [packed_106]
  decide +kernel

private def chunkData107 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x500002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x5000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_107_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) 0 = chunkData107.getD 0 zero := by
  decide +kernel

private theorem chunk_107_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) 1 = chunkData107.getD 1 zero := by
  decide +kernel

private theorem chunk_107_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) 2 = chunkData107.getD 2 zero := by
  decide +kernel

private theorem chunk_107_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) 3 = chunkData107.getD 3 zero := by
  decide +kernel

private theorem chunk_107_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) 4 = chunkData107.getD 4 zero := by
  decide +kernel

private theorem chunk_107_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) 5 = chunkData107.getD 5 zero := by
  decide +kernel

private theorem chunks_107 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) b = chunkData107.getD b.val zero := by
  fin_cases b
  · exact chunk_107_0
  · exact chunk_107_1
  · exact chunk_107_2
  · exact chunk_107_3
  · exact chunk_107_4
  · exact chunk_107_5

theorem packed_107 : pack 3 (original 107) = packedSource 107 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 107)) = packedSource 107
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 107) = (fun b => chunkData107.getD b.val zero) from funext chunks_107]
  decide +kernel

theorem step_107 : checkStep 3 original boundedTrace 107 = true := by
  unfold checkStep
  rw [packed_107]
  decide +kernel

private def chunkData108 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x500810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x5000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_108_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) 0 = chunkData108.getD 0 zero := by
  decide +kernel

private theorem chunk_108_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) 1 = chunkData108.getD 1 zero := by
  decide +kernel

private theorem chunk_108_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) 2 = chunkData108.getD 2 zero := by
  decide +kernel

private theorem chunk_108_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) 3 = chunkData108.getD 3 zero := by
  decide +kernel

private theorem chunk_108_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) 4 = chunkData108.getD 4 zero := by
  decide +kernel

private theorem chunk_108_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) 5 = chunkData108.getD 5 zero := by
  decide +kernel

private theorem chunks_108 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) b = chunkData108.getD b.val zero := by
  fin_cases b
  · exact chunk_108_0
  · exact chunk_108_1
  · exact chunk_108_2
  · exact chunk_108_3
  · exact chunk_108_4
  · exact chunk_108_5

theorem packed_108 : pack 3 (original 108) = packedSource 108 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 108)) = packedSource 108
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 108) = (fun b => chunkData108.getD b.val zero) from funext chunks_108]
  decide +kernel

theorem step_108 : checkStep 3 original boundedTrace 108 = true := by
  unfold checkStep
  rw [packed_108]
  decide +kernel

private def chunkData109 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x408c00008520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8c4000002085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_109_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) 0 = chunkData109.getD 0 zero := by
  decide +kernel

private theorem chunk_109_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) 1 = chunkData109.getD 1 zero := by
  decide +kernel

private theorem chunk_109_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) 2 = chunkData109.getD 2 zero := by
  decide +kernel

private theorem chunk_109_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) 3 = chunkData109.getD 3 zero := by
  decide +kernel

private theorem chunk_109_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) 4 = chunkData109.getD 4 zero := by
  decide +kernel

private theorem chunk_109_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) 5 = chunkData109.getD 5 zero := by
  decide +kernel

private theorem chunks_109 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) b = chunkData109.getD b.val zero := by
  fin_cases b
  · exact chunk_109_0
  · exact chunk_109_1
  · exact chunk_109_2
  · exact chunk_109_3
  · exact chunk_109_4
  · exact chunk_109_5

theorem packed_109 : pack 3 (original 109) = packedSource 109 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 109)) = packedSource 109
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 109) = (fun b => chunkData109.getD b.val zero) from funext chunks_109]
  decide +kernel

theorem step_109 : checkStep 3 original boundedTrace 109 = true := by
  unfold checkStep
  rw [packed_109]
  decide +kernel

private def chunkData110 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x408c41b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8c40be4e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_110_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) 0 = chunkData110.getD 0 zero := by
  decide +kernel

private theorem chunk_110_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) 1 = chunkData110.getD 1 zero := by
  decide +kernel

private theorem chunk_110_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) 2 = chunkData110.getD 2 zero := by
  decide +kernel

private theorem chunk_110_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) 3 = chunkData110.getD 3 zero := by
  decide +kernel

private theorem chunk_110_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) 4 = chunkData110.getD 4 zero := by
  decide +kernel

private theorem chunk_110_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) 5 = chunkData110.getD 5 zero := by
  decide +kernel

private theorem chunks_110 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) b = chunkData110.getD b.val zero := by
  fin_cases b
  · exact chunk_110_0
  · exact chunk_110_1
  · exact chunk_110_2
  · exact chunk_110_3
  · exact chunk_110_4
  · exact chunk_110_5

theorem packed_110 : pack 3 (original 110) = packedSource 110 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 110)) = packedSource 110
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 110) = (fun b => chunkData110.getD b.val zero) from funext chunks_110]
  decide +kernel

theorem step_110 : checkStep 3 original boundedTrace 110 = true := by
  unfold checkStep
  rw [packed_110]
  decide +kernel

private def chunkData111 : Array Row := #[(⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x0, 0x0⟩ : Row), (⟨0x55000000bbb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x22000000444b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩ : Row), (⟨0x0, 0x0⟩ : Row)]

private theorem chunk_111_0 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) 0 = chunkData111.getD 0 zero := by
  decide +kernel

private theorem chunk_111_1 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) 1 = chunkData111.getD 1 zero := by
  decide +kernel

private theorem chunk_111_2 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) 2 = chunkData111.getD 2 zero := by
  decide +kernel

private theorem chunk_111_3 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) 3 = chunkData111.getD 3 zero := by
  decide +kernel

private theorem chunk_111_4 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) 4 = chunkData111.getD 4 zero := by
  decide +kernel

private theorem chunk_111_5 : sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) 5 = chunkData111.getD 5 zero := by
  decide +kernel

private theorem chunks_111 (b : Fin 6) : sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) b = chunkData111.getD b.val zero := by
  fin_cases b
  · exact chunk_111_0
  · exact chunk_111_1
  · exact chunk_111_2
  · exact chunk_111_3
  · exact chunk_111_4
  · exact chunk_111_5

theorem packed_111 : pack 3 (original 111) = packedSource 111 := by
  change pack 3 (SparseRow.ofIndexed (sourceEntry 111)) = packedSource 111
  rw [pack_ofIndexed_chunks3 (m := 6) (k := 384), show sourceChunk3 (m := 6) (k := 384) (sourceEntry 111) = (fun b => chunkData111.getD b.val zero) from funext chunks_111]
  decide +kernel

theorem step_111 : checkStep 3 original boundedTrace 111 = true := by
  unfold checkStep
  rw [packed_111]
  decide +kernel

theorem checkpoint_13 : runRows 3 2304 sourceNat (List.range' 104 8) (state 104) = state 112 := by
  decide +kernel

end Brent.Paper2.Orbit.DPS48
