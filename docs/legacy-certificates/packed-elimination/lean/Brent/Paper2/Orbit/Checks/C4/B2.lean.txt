import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C4

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_48_data : Array Row := #[(⟨93918049861808, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_48_0 : sourceChunk .c4 48 0 =
    source_48_data.getD 0 zero := by decide +kernel

private theorem source_48_1 : sourceChunk .c4 48 1 =
    source_48_data.getD 1 zero := by decide +kernel

private theorem source_48_2 : sourceChunk .c4 48 2 =
    source_48_data.getD 2 zero := by decide +kernel

private theorem source_48_3 : sourceChunk .c4 48 3 =
    source_48_data.getD 3 zero := by decide +kernel

private theorem source_48_4 : sourceChunk .c4 48 4 =
    source_48_data.getD 4 zero := by decide +kernel

private theorem source_48_5 : sourceChunk .c4 48 5 =
    source_48_data.getD 5 zero := by decide +kernel

private theorem source_48_chunks (b : Fin 6) : sourceChunk .c4 48 b =
    source_48_data.getD b.val zero := by
  fin_cases b
  · exact source_48_0
  · exact source_48_1
  · exact source_48_2
  · exact source_48_3
  · exact source_48_4
  · exact source_48_5

private theorem source_48 : pack 2 (original .c4 48) = (⟨93918049861808, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 48 =
    (fun b => source_48_data.getD b.val zero) from funext source_48_chunks]
  decide +kernel

theorem orbit_c4_step_48 : checkStep 2 (original .c4) witness_c4 48 = true := by
  unfold checkStep
  rw [source_48]
  decide +kernel

private def source_49_data : Array Row := #[(⟨93921483685888, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_49_0 : sourceChunk .c4 49 0 =
    source_49_data.getD 0 zero := by decide +kernel

private theorem source_49_1 : sourceChunk .c4 49 1 =
    source_49_data.getD 1 zero := by decide +kernel

private theorem source_49_2 : sourceChunk .c4 49 2 =
    source_49_data.getD 2 zero := by decide +kernel

private theorem source_49_3 : sourceChunk .c4 49 3 =
    source_49_data.getD 3 zero := by decide +kernel

private theorem source_49_4 : sourceChunk .c4 49 4 =
    source_49_data.getD 4 zero := by decide +kernel

private theorem source_49_5 : sourceChunk .c4 49 5 =
    source_49_data.getD 5 zero := by decide +kernel

private theorem source_49_chunks (b : Fin 6) : sourceChunk .c4 49 b =
    source_49_data.getD b.val zero := by
  fin_cases b
  · exact source_49_0
  · exact source_49_1
  · exact source_49_2
  · exact source_49_3
  · exact source_49_4
  · exact source_49_5

private theorem source_49 : pack 2 (original .c4 49) = (⟨93921483685888, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 49 =
    (fun b => source_49_data.getD b.val zero) from funext source_49_chunks]
  decide +kernel

theorem orbit_c4_step_49 : checkStep 2 (original .c4) witness_c4 49 = true := by
  unfold checkStep
  rw [source_49]
  decide +kernel

private def source_50_data : Array Row := #[(⟨64388598094591192492201213952, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_50_0 : sourceChunk .c4 50 0 =
    source_50_data.getD 0 zero := by decide +kernel

private theorem source_50_1 : sourceChunk .c4 50 1 =
    source_50_data.getD 1 zero := by decide +kernel

private theorem source_50_2 : sourceChunk .c4 50 2 =
    source_50_data.getD 2 zero := by decide +kernel

private theorem source_50_3 : sourceChunk .c4 50 3 =
    source_50_data.getD 3 zero := by decide +kernel

private theorem source_50_4 : sourceChunk .c4 50 4 =
    source_50_data.getD 4 zero := by decide +kernel

private theorem source_50_5 : sourceChunk .c4 50 5 =
    source_50_data.getD 5 zero := by decide +kernel

private theorem source_50_chunks (b : Fin 6) : sourceChunk .c4 50 b =
    source_50_data.getD b.val zero := by
  fin_cases b
  · exact source_50_0
  · exact source_50_1
  · exact source_50_2
  · exact source_50_3
  · exact source_50_4
  · exact source_50_5

private theorem source_50 : pack 2 (original .c4 50) = (⟨64388598094591192492201213952, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 50 =
    (fun b => source_50_data.getD b.val zero) from funext source_50_chunks]
  decide +kernel

theorem orbit_c4_step_50 : checkStep 2 (original .c4) witness_c4 50 = true := by
  unfold checkStep
  rw [source_50]
  decide +kernel

private def source_51_data : Array Row := #[(⟨64388613481526066021501239296, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_51_0 : sourceChunk .c4 51 0 =
    source_51_data.getD 0 zero := by decide +kernel

private theorem source_51_1 : sourceChunk .c4 51 1 =
    source_51_data.getD 1 zero := by decide +kernel

private theorem source_51_2 : sourceChunk .c4 51 2 =
    source_51_data.getD 2 zero := by decide +kernel

private theorem source_51_3 : sourceChunk .c4 51 3 =
    source_51_data.getD 3 zero := by decide +kernel

private theorem source_51_4 : sourceChunk .c4 51 4 =
    source_51_data.getD 4 zero := by decide +kernel

private theorem source_51_5 : sourceChunk .c4 51 5 =
    source_51_data.getD 5 zero := by decide +kernel

private theorem source_51_chunks (b : Fin 6) : sourceChunk .c4 51 b =
    source_51_data.getD b.val zero := by
  fin_cases b
  · exact source_51_0
  · exact source_51_1
  · exact source_51_2
  · exact source_51_3
  · exact source_51_4
  · exact source_51_5

private theorem source_51 : pack 2 (original .c4 51) = (⟨64388613481526066021501239296, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 51 =
    (fun b => source_51_data.getD b.val zero) from funext source_51_chunks]
  decide +kernel

theorem orbit_c4_step_51 : checkStep 2 (original .c4) witness_c4 51 = true := by
  unfold checkStep
  rw [source_51]
  decide +kernel

private def source_52_data : Array Row := #[(⟨14812491433106894840635159334343450801733632, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_52_0 : sourceChunk .c4 52 0 =
    source_52_data.getD 0 zero := by decide +kernel

private theorem source_52_1 : sourceChunk .c4 52 1 =
    source_52_data.getD 1 zero := by decide +kernel

private theorem source_52_2 : sourceChunk .c4 52 2 =
    source_52_data.getD 2 zero := by decide +kernel

private theorem source_52_3 : sourceChunk .c4 52 3 =
    source_52_data.getD 3 zero := by decide +kernel

private theorem source_52_4 : sourceChunk .c4 52 4 =
    source_52_data.getD 4 zero := by decide +kernel

private theorem source_52_5 : sourceChunk .c4 52 5 =
    source_52_data.getD 5 zero := by decide +kernel

private theorem source_52_chunks (b : Fin 6) : sourceChunk .c4 52 b =
    source_52_data.getD b.val zero := by
  fin_cases b
  · exact source_52_0
  · exact source_52_1
  · exact source_52_2
  · exact source_52_3
  · exact source_52_4
  · exact source_52_5

private theorem source_52 : pack 2 (original .c4 52) = (⟨14812491433106894840635159334343450801733632, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 52 =
    (fun b => source_52_data.getD b.val zero) from funext source_52_chunks]
  decide +kernel

theorem orbit_c4_step_52 : checkStep 2 (original .c4) witness_c4 52 = true := by
  unfold checkStep
  rw [source_52]
  decide +kernel

private def source_53_data : Array Row := #[(⟨14812826475407841991383082848841505829814272, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_53_0 : sourceChunk .c4 53 0 =
    source_53_data.getD 0 zero := by decide +kernel

private theorem source_53_1 : sourceChunk .c4 53 1 =
    source_53_data.getD 1 zero := by decide +kernel

private theorem source_53_2 : sourceChunk .c4 53 2 =
    source_53_data.getD 2 zero := by decide +kernel

private theorem source_53_3 : sourceChunk .c4 53 3 =
    source_53_data.getD 3 zero := by decide +kernel

private theorem source_53_4 : sourceChunk .c4 53 4 =
    source_53_data.getD 4 zero := by decide +kernel

private theorem source_53_5 : sourceChunk .c4 53 5 =
    source_53_data.getD 5 zero := by decide +kernel

private theorem source_53_chunks (b : Fin 6) : sourceChunk .c4 53 b =
    source_53_data.getD b.val zero := by
  fin_cases b
  · exact source_53_0
  · exact source_53_1
  · exact source_53_2
  · exact source_53_3
  · exact source_53_4
  · exact source_53_5

private theorem source_53 : pack 2 (original .c4 53) = (⟨14812826475407841991383082848841505829814272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 53 =
    (fun b => source_53_data.getD b.val zero) from funext source_53_chunks]
  decide +kernel

theorem orbit_c4_step_53 : checkStep 2 (original .c4) witness_c4 53 = true := by
  unfold checkStep
  rw [source_53]
  decide +kernel

private def source_54_data : Array Row := #[(⟨1521480730051567077003341575335615851841436463591413776384, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_54_0 : sourceChunk .c4 54 0 =
    source_54_data.getD 0 zero := by decide +kernel

private theorem source_54_1 : sourceChunk .c4 54 1 =
    source_54_data.getD 1 zero := by decide +kernel

private theorem source_54_2 : sourceChunk .c4 54 2 =
    source_54_data.getD 2 zero := by decide +kernel

private theorem source_54_3 : sourceChunk .c4 54 3 =
    source_54_data.getD 3 zero := by decide +kernel

private theorem source_54_4 : sourceChunk .c4 54 4 =
    source_54_data.getD 4 zero := by decide +kernel

private theorem source_54_5 : sourceChunk .c4 54 5 =
    source_54_data.getD 5 zero := by decide +kernel

private theorem source_54_chunks (b : Fin 6) : sourceChunk .c4 54 b =
    source_54_data.getD b.val zero := by
  fin_cases b
  · exact source_54_0
  · exact source_54_1
  · exact source_54_2
  · exact source_54_3
  · exact source_54_4
  · exact source_54_5

private theorem source_54 : pack 2 (original .c4 54) = (⟨1521480730051567077003341575335615851841436463591413776384, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 54 =
    (fun b => source_54_data.getD b.val zero) from funext source_54_chunks]
  decide +kernel

theorem orbit_c4_step_54 : checkStep 2 (original .c4) witness_c4 54 = true := by
  unfold checkStep
  rw [source_54]
  decide +kernel

private def source_55_data : Array Row := #[(⟨1521481972903808650787279799228458977918329161941501607936, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_55_0 : sourceChunk .c4 55 0 =
    source_55_data.getD 0 zero := by decide +kernel

private theorem source_55_1 : sourceChunk .c4 55 1 =
    source_55_data.getD 1 zero := by decide +kernel

private theorem source_55_2 : sourceChunk .c4 55 2 =
    source_55_data.getD 2 zero := by decide +kernel

private theorem source_55_3 : sourceChunk .c4 55 3 =
    source_55_data.getD 3 zero := by decide +kernel

private theorem source_55_4 : sourceChunk .c4 55 4 =
    source_55_data.getD 4 zero := by decide +kernel

private theorem source_55_5 : sourceChunk .c4 55 5 =
    source_55_data.getD 5 zero := by decide +kernel

private theorem source_55_chunks (b : Fin 6) : sourceChunk .c4 55 b =
    source_55_data.getD b.val zero := by
  fin_cases b
  · exact source_55_0
  · exact source_55_1
  · exact source_55_2
  · exact source_55_3
  · exact source_55_4
  · exact source_55_5

private theorem source_55 : pack 2 (original .c4 55) = (⟨1521481972903808650787279799228458977918329161941501607936, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 55 =
    (fun b => source_55_data.getD b.val zero) from funext source_55_chunks]
  decide +kernel

theorem orbit_c4_step_55 : checkStep 2 (original .c4) witness_c4 55 = true := by
  unfold checkStep
  rw [source_55]
  decide +kernel

private def source_56_data : Array Row := #[(⟨1374957280928585279423699799430354841297398329468308380539105092567040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_56_0 : sourceChunk .c4 56 0 =
    source_56_data.getD 0 zero := by decide +kernel

private theorem source_56_1 : sourceChunk .c4 56 1 =
    source_56_data.getD 1 zero := by decide +kernel

private theorem source_56_2 : sourceChunk .c4 56 2 =
    source_56_data.getD 2 zero := by decide +kernel

private theorem source_56_3 : sourceChunk .c4 56 3 =
    source_56_data.getD 3 zero := by decide +kernel

private theorem source_56_4 : sourceChunk .c4 56 4 =
    source_56_data.getD 4 zero := by decide +kernel

private theorem source_56_5 : sourceChunk .c4 56 5 =
    source_56_data.getD 5 zero := by decide +kernel

private theorem source_56_chunks (b : Fin 6) : sourceChunk .c4 56 b =
    source_56_data.getD b.val zero := by
  fin_cases b
  · exact source_56_0
  · exact source_56_1
  · exact source_56_2
  · exact source_56_3
  · exact source_56_4
  · exact source_56_5

private theorem source_56 : pack 2 (original .c4 56) = (⟨1374957280928585279423699799430354841297398329468308380539105092567040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 56 =
    (fun b => source_56_data.getD b.val zero) from funext source_56_chunks]
  decide +kernel

theorem orbit_c4_step_56 : checkStep 2 (original .c4) witness_c4 56 = true := by
  unfold checkStep
  rw [source_56]
  decide +kernel

private def source_57_data : Array Row := #[(⟨1377976780887367042615372137887993902532137685863006815585528820269056, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_57_0 : sourceChunk .c4 57 0 =
    source_57_data.getD 0 zero := by decide +kernel

private theorem source_57_1 : sourceChunk .c4 57 1 =
    source_57_data.getD 1 zero := by decide +kernel

private theorem source_57_2 : sourceChunk .c4 57 2 =
    source_57_data.getD 2 zero := by decide +kernel

private theorem source_57_3 : sourceChunk .c4 57 3 =
    source_57_data.getD 3 zero := by decide +kernel

private theorem source_57_4 : sourceChunk .c4 57 4 =
    source_57_data.getD 4 zero := by decide +kernel

private theorem source_57_5 : sourceChunk .c4 57 5 =
    source_57_data.getD 5 zero := by decide +kernel

private theorem source_57_chunks (b : Fin 6) : sourceChunk .c4 57 b =
    source_57_data.getD b.val zero := by
  fin_cases b
  · exact source_57_0
  · exact source_57_1
  · exact source_57_2
  · exact source_57_3
  · exact source_57_4
  · exact source_57_5

private theorem source_57 : pack 2 (original .c4 57) = (⟨1377976780887367042615372137887993902532137685863006815585528820269056, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 57 =
    (fun b => source_57_data.getD b.val zero) from funext source_57_chunks]
  decide +kernel

theorem orbit_c4_step_57 : checkStep 2 (original .c4) witness_c4 57 = true := by
  unfold checkStep
  rw [source_57]
  decide +kernel

private def source_58_data : Array Row := #[(⟨122410905930625713164120625129632539969807997452437090276690636931086938666437613453312, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_58_0 : sourceChunk .c4 58 0 =
    source_58_data.getD 0 zero := by decide +kernel

private theorem source_58_1 : sourceChunk .c4 58 1 =
    source_58_data.getD 1 zero := by decide +kernel

private theorem source_58_2 : sourceChunk .c4 58 2 =
    source_58_data.getD 2 zero := by decide +kernel

private theorem source_58_3 : sourceChunk .c4 58 3 =
    source_58_data.getD 3 zero := by decide +kernel

private theorem source_58_4 : sourceChunk .c4 58 4 =
    source_58_data.getD 4 zero := by decide +kernel

private theorem source_58_5 : sourceChunk .c4 58 5 =
    source_58_data.getD 5 zero := by decide +kernel

private theorem source_58_chunks (b : Fin 6) : sourceChunk .c4 58 b =
    source_58_data.getD b.val zero := by
  fin_cases b
  · exact source_58_0
  · exact source_58_1
  · exact source_58_2
  · exact source_58_3
  · exact source_58_4
  · exact source_58_5

private theorem source_58 : pack 2 (original .c4 58) = (⟨122410905930625713164120625129632539969807997452437090276690636931086938666437613453312, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 58 =
    (fun b => source_58_data.getD b.val zero) from funext source_58_chunks]
  decide +kernel

theorem orbit_c4_step_58 : checkStep 2 (original .c4) witness_c4 58 = true := by
  unfold checkStep
  rw [source_58]
  decide +kernel

private def source_59_data : Array Row := #[(⟨122411440126001442707401621930627109316665681553139179364441329547520210263700542586880, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_59_0 : sourceChunk .c4 59 0 =
    source_59_data.getD 0 zero := by decide +kernel

private theorem source_59_1 : sourceChunk .c4 59 1 =
    source_59_data.getD 1 zero := by decide +kernel

private theorem source_59_2 : sourceChunk .c4 59 2 =
    source_59_data.getD 2 zero := by decide +kernel

private theorem source_59_3 : sourceChunk .c4 59 3 =
    source_59_data.getD 3 zero := by decide +kernel

private theorem source_59_4 : sourceChunk .c4 59 4 =
    source_59_data.getD 4 zero := by decide +kernel

private theorem source_59_5 : sourceChunk .c4 59 5 =
    source_59_data.getD 5 zero := by decide +kernel

private theorem source_59_chunks (b : Fin 6) : sourceChunk .c4 59 b =
    source_59_data.getD b.val zero := by
  fin_cases b
  · exact source_59_0
  · exact source_59_1
  · exact source_59_2
  · exact source_59_3
  · exact source_59_4
  · exact source_59_5

private theorem source_59 : pack 2 (original .c4 59) = (⟨122411440126001442707401621930627109316665681553139179364441329547520210263700542586880, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 59 =
    (fun b => source_59_data.getD b.val zero) from funext source_59_chunks]
  decide +kernel

theorem orbit_c4_step_59 : checkStep 2 (original .c4) witness_c4 59 = true := by
  unfold checkStep
  rw [source_59]
  decide +kernel

private def source_60_data : Array Row := #[(⟨508364947047260806043933084353961790677598293525290989250879846526247328796192942686470934273982464, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_60_0 : sourceChunk .c4 60 0 =
    source_60_data.getD 0 zero := by decide +kernel

private theorem source_60_1 : sourceChunk .c4 60 1 =
    source_60_data.getD 1 zero := by decide +kernel

private theorem source_60_2 : sourceChunk .c4 60 2 =
    source_60_data.getD 2 zero := by decide +kernel

private theorem source_60_3 : sourceChunk .c4 60 3 =
    source_60_data.getD 3 zero := by decide +kernel

private theorem source_60_4 : sourceChunk .c4 60 4 =
    source_60_data.getD 4 zero := by decide +kernel

private theorem source_60_5 : sourceChunk .c4 60 5 =
    source_60_data.getD 5 zero := by decide +kernel

private theorem source_60_chunks (b : Fin 6) : sourceChunk .c4 60 b =
    source_60_data.getD b.val zero := by
  fin_cases b
  · exact source_60_0
  · exact source_60_1
  · exact source_60_2
  · exact source_60_3
  · exact source_60_4
  · exact source_60_5

private theorem source_60 : pack 2 (original .c4 60) = (⟨508364947047260806043933084353961790677598293525290989250879846526247328796192942686470934273982464, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 60 =
    (fun b => source_60_data.getD b.val zero) from funext source_60_chunks]
  decide +kernel

theorem orbit_c4_step_60 : checkStep 2 (original .c4) witness_c4 60 = true := by
  unfold checkStep
  rw [source_60]
  decide +kernel

private def source_61_data : Array Row := #[(⟨510470003823408468207453667990321161942099552170644887096293295291174707206018281164328549006442496, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_61_0 : sourceChunk .c4 61 0 =
    source_61_data.getD 0 zero := by decide +kernel

private theorem source_61_1 : sourceChunk .c4 61 1 =
    source_61_data.getD 1 zero := by decide +kernel

private theorem source_61_2 : sourceChunk .c4 61 2 =
    source_61_data.getD 2 zero := by decide +kernel

private theorem source_61_3 : sourceChunk .c4 61 3 =
    source_61_data.getD 3 zero := by decide +kernel

private theorem source_61_4 : sourceChunk .c4 61 4 =
    source_61_data.getD 4 zero := by decide +kernel

private theorem source_61_5 : sourceChunk .c4 61 5 =
    source_61_data.getD 5 zero := by decide +kernel

private theorem source_61_chunks (b : Fin 6) : sourceChunk .c4 61 b =
    source_61_data.getD b.val zero := by
  fin_cases b
  · exact source_61_0
  · exact source_61_1
  · exact source_61_2
  · exact source_61_3
  · exact source_61_4
  · exact source_61_5

private theorem source_61 : pack 2 (original .c4 61) = (⟨510470003823408468207453667990321161942099552170644887096293295291174707206018281164328549006442496, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 61 =
    (fun b => source_61_data.getD b.val zero) from funext source_61_chunks]
  decide +kernel

theorem orbit_c4_step_61 : checkStep 2 (original .c4) witness_c4 61 = true := by
  unfold checkStep
  rw [source_61]
  decide +kernel

private def source_62_data : Array Row := #[(⟨122650288866483997714942871674637299279982208303162692007629566742524352586848433472730528589793480015593699540992, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_62_0 : sourceChunk .c4 62 0 =
    source_62_data.getD 0 zero := by decide +kernel

private theorem source_62_1 : sourceChunk .c4 62 1 =
    source_62_data.getD 1 zero := by decide +kernel

private theorem source_62_2 : sourceChunk .c4 62 2 =
    source_62_data.getD 2 zero := by decide +kernel

private theorem source_62_3 : sourceChunk .c4 62 3 =
    source_62_data.getD 3 zero := by decide +kernel

private theorem source_62_4 : sourceChunk .c4 62 4 =
    source_62_data.getD 4 zero := by decide +kernel

private theorem source_62_5 : sourceChunk .c4 62 5 =
    source_62_data.getD 5 zero := by decide +kernel

private theorem source_62_chunks (b : Fin 6) : sourceChunk .c4 62 b =
    source_62_data.getD b.val zero := by
  fin_cases b
  · exact source_62_0
  · exact source_62_1
  · exact source_62_2
  · exact source_62_3
  · exact source_62_4
  · exact source_62_5

private theorem source_62 : pack 2 (original .c4 62) = (⟨122650288866483997714942871674637299279982208303162692007629566742524352586848433472730528589793480015593699540992, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 62 =
    (fun b => source_62_data.getD b.val zero) from funext source_62_chunks]
  decide +kernel

theorem orbit_c4_step_62 : checkStep 2 (original .c4) witness_c4 62 = true := by
  unfold checkStep
  rw [source_62]
  decide +kernel

private def source_63_data : Array Row := #[(⟨123091923936275714663576014358325706778987431988502341141004473804210429996604909986090179264233046549342730584064, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_63_0 : sourceChunk .c4 63 0 =
    source_63_data.getD 0 zero := by decide +kernel

private theorem source_63_1 : sourceChunk .c4 63 1 =
    source_63_data.getD 1 zero := by decide +kernel

private theorem source_63_2 : sourceChunk .c4 63 2 =
    source_63_data.getD 2 zero := by decide +kernel

private theorem source_63_3 : sourceChunk .c4 63 3 =
    source_63_data.getD 3 zero := by decide +kernel

private theorem source_63_4 : sourceChunk .c4 63 4 =
    source_63_data.getD 4 zero := by decide +kernel

private theorem source_63_5 : sourceChunk .c4 63 5 =
    source_63_data.getD 5 zero := by decide +kernel

private theorem source_63_chunks (b : Fin 6) : sourceChunk .c4 63 b =
    source_63_data.getD b.val zero := by
  fin_cases b
  · exact source_63_0
  · exact source_63_1
  · exact source_63_2
  · exact source_63_3
  · exact source_63_4
  · exact source_63_5

private theorem source_63 : pack 2 (original .c4 63) = (⟨123091923936275714663576014358325706778987431988502341141004473804210429996604909986090179264233046549342730584064, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 63 =
    (fun b => source_63_data.getD b.val zero) from funext source_63_chunks]
  decide +kernel

theorem orbit_c4_step_63 : checkStep 2 (original .c4) witness_c4 63 = true := by
  unfold checkStep
  rw [source_63]
  decide +kernel

private def source_64_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2730531343256551510315675759748361205933068665166406271225520838535006238907371460842533681297604752511774646895268787497887334400, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_64_0 : sourceChunk .c4 64 0 =
    source_64_data.getD 0 zero := by decide +kernel

private theorem source_64_1 : sourceChunk .c4 64 1 =
    source_64_data.getD 1 zero := by decide +kernel

private theorem source_64_2 : sourceChunk .c4 64 2 =
    source_64_data.getD 2 zero := by decide +kernel

private theorem source_64_3 : sourceChunk .c4 64 3 =
    source_64_data.getD 3 zero := by decide +kernel

private theorem source_64_4 : sourceChunk .c4 64 4 =
    source_64_data.getD 4 zero := by decide +kernel

private theorem source_64_5 : sourceChunk .c4 64 5 =
    source_64_data.getD 5 zero := by decide +kernel

private theorem source_64_chunks (b : Fin 6) : sourceChunk .c4 64 b =
    source_64_data.getD b.val zero := by
  fin_cases b
  · exact source_64_0
  · exact source_64_1
  · exact source_64_2
  · exact source_64_3
  · exact source_64_4
  · exact source_64_5

private theorem source_64 : pack 2 (original .c4 64) = (⟨2730531343256551510315675759748361205933068665166406271225520838535006238907371460842533681297604752511774646895268787497887334400, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 64 =
    (fun b => source_64_data.getD b.val zero) from funext source_64_chunks]
  decide +kernel

theorem orbit_c4_step_64 : checkStep 2 (original .c4) witness_c4 64 = true := by
  unfold checkStep
  rw [source_64]
  decide +kernel

private def source_65_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2730594819312752385273774216552928924311510020092740761100791331076952067248902610601939931015944699328238714113853916956109832192, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_65_0 : sourceChunk .c4 65 0 =
    source_65_data.getD 0 zero := by decide +kernel

private theorem source_65_1 : sourceChunk .c4 65 1 =
    source_65_data.getD 1 zero := by decide +kernel

private theorem source_65_2 : sourceChunk .c4 65 2 =
    source_65_data.getD 2 zero := by decide +kernel

private theorem source_65_3 : sourceChunk .c4 65 3 =
    source_65_data.getD 3 zero := by decide +kernel

private theorem source_65_4 : sourceChunk .c4 65 4 =
    source_65_data.getD 4 zero := by decide +kernel

private theorem source_65_5 : sourceChunk .c4 65 5 =
    source_65_data.getD 5 zero := by decide +kernel

private theorem source_65_chunks (b : Fin 6) : sourceChunk .c4 65 b =
    source_65_data.getD b.val zero := by
  fin_cases b
  · exact source_65_0
  · exact source_65_1
  · exact source_65_2
  · exact source_65_3
  · exact source_65_4
  · exact source_65_5

private theorem source_65 : pack 2 (original .c4 65) = (⟨2730594819312752385273774216552928924311510020092740761100791331076952067248902610601939931015944699328238714113853916956109832192, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 65 =
    (fun b => source_65_data.getD b.val zero) from funext source_65_chunks]
  decide +kernel

theorem orbit_c4_step_65 : checkStep 2 (original .c4) witness_c4 65 = true := by
  unfold checkStep
  rw [source_65]
  decide +kernel

private def source_66_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨1630515333302236777133907096213971256858234248703232060652508866757995803806465392467329242327035183044010848122994708319768215746815393661976576, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_66_0 : sourceChunk .c4 66 0 =
    source_66_data.getD 0 zero := by decide +kernel

private theorem source_66_1 : sourceChunk .c4 66 1 =
    source_66_data.getD 1 zero := by decide +kernel

private theorem source_66_2 : sourceChunk .c4 66 2 =
    source_66_data.getD 2 zero := by decide +kernel

private theorem source_66_3 : sourceChunk .c4 66 3 =
    source_66_data.getD 3 zero := by decide +kernel

private theorem source_66_4 : sourceChunk .c4 66 4 =
    source_66_data.getD 4 zero := by decide +kernel

private theorem source_66_5 : sourceChunk .c4 66 5 =
    source_66_data.getD 5 zero := by decide +kernel

private theorem source_66_chunks (b : Fin 6) : sourceChunk .c4 66 b =
    source_66_data.getD b.val zero := by
  fin_cases b
  · exact source_66_0
  · exact source_66_1
  · exact source_66_2
  · exact source_66_3
  · exact source_66_4
  · exact source_66_5

private theorem source_66 : pack 2 (original .c4 66) = (⟨1630515333302236777133907096213971256858234248703232060652508866757995803806465392467329242327035183044010848122994708319768215746815393661976576, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 66 =
    (fun b => source_66_data.getD b.val zero) from funext source_66_chunks]
  decide +kernel

theorem orbit_c4_step_66 : checkStep 2 (original .c4) witness_c4 66 = true := by
  unfold checkStep
  rw [source_66]
  decide +kernel

private def source_67_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨1630515402987522385896817296809488673791625520474930161106876785191645465027293551841493576140868733706862533278480222115847274238676584319942656, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_67_0 : sourceChunk .c4 67 0 =
    source_67_data.getD 0 zero := by decide +kernel

private theorem source_67_1 : sourceChunk .c4 67 1 =
    source_67_data.getD 1 zero := by decide +kernel

private theorem source_67_2 : sourceChunk .c4 67 2 =
    source_67_data.getD 2 zero := by decide +kernel

private theorem source_67_3 : sourceChunk .c4 67 3 =
    source_67_data.getD 3 zero := by decide +kernel

private theorem source_67_4 : sourceChunk .c4 67 4 =
    source_67_data.getD 4 zero := by decide +kernel

private theorem source_67_5 : sourceChunk .c4 67 5 =
    source_67_data.getD 5 zero := by decide +kernel

private theorem source_67_chunks (b : Fin 6) : sourceChunk .c4 67 b =
    source_67_data.getD b.val zero := by
  fin_cases b
  · exact source_67_0
  · exact source_67_1
  · exact source_67_2
  · exact source_67_3
  · exact source_67_4
  · exact source_67_5

private theorem source_67 : pack 2 (original .c4 67) = (⟨1630515402987522385896817296809488673791625520474930161106876785191645465027293551841493576140868733706862533278480222115847274238676584319942656, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 67 =
    (fun b => source_67_data.getD b.val zero) from funext source_67_chunks]
  decide +kernel

theorem orbit_c4_step_67 : checkStep 2 (original .c4) witness_c4 67 = true := by
  unfold checkStep
  rw [source_67]
  decide +kernel

private def source_68_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨439038670870113966724915444545218600689406151193421748094991142913952873382499855243757126855622550043444087158342208068959435590302115354467347966023763492864, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_68_0 : sourceChunk .c4 68 0 =
    source_68_data.getD 0 zero := by decide +kernel

private theorem source_68_1 : sourceChunk .c4 68 1 =
    source_68_data.getD 1 zero := by decide +kernel

private theorem source_68_2 : sourceChunk .c4 68 2 =
    source_68_data.getD 2 zero := by decide +kernel

private theorem source_68_3 : sourceChunk .c4 68 3 =
    source_68_data.getD 3 zero := by decide +kernel

private theorem source_68_4 : sourceChunk .c4 68 4 =
    source_68_data.getD 4 zero := by decide +kernel

private theorem source_68_5 : sourceChunk .c4 68 5 =
    source_68_data.getD 5 zero := by decide +kernel

private theorem source_68_chunks (b : Fin 6) : sourceChunk .c4 68 b =
    source_68_data.getD b.val zero := by
  fin_cases b
  · exact source_68_0
  · exact source_68_1
  · exact source_68_2
  · exact source_68_3
  · exact source_68_4
  · exact source_68_5

private theorem source_68 : pack 2 (original .c4 68) = (⟨439038670870113966724915444545218600689406151193421748094991142913952873382499855243757126855622550043444087158342208068959435590302115354467347966023763492864, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 68 =
    (fun b => source_68_data.getD b.val zero) from funext source_68_chunks]
  decide +kernel

theorem orbit_c4_step_68 : checkStep 2 (original .c4) witness_c4 68 = true := by
  unfold checkStep
  rw [source_68]
  decide +kernel

private def source_69_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨439051894959439329445197434976801258893161842015623807257615982629090561039287408365286942624443868622135972956589943319920543692317557275766068218122651828224, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_69_0 : sourceChunk .c4 69 0 =
    source_69_data.getD 0 zero := by decide +kernel

private theorem source_69_1 : sourceChunk .c4 69 1 =
    source_69_data.getD 1 zero := by decide +kernel

private theorem source_69_2 : sourceChunk .c4 69 2 =
    source_69_data.getD 2 zero := by decide +kernel

private theorem source_69_3 : sourceChunk .c4 69 3 =
    source_69_data.getD 3 zero := by decide +kernel

private theorem source_69_4 : sourceChunk .c4 69 4 =
    source_69_data.getD 4 zero := by decide +kernel

private theorem source_69_5 : sourceChunk .c4 69 5 =
    source_69_data.getD 5 zero := by decide +kernel

private theorem source_69_chunks (b : Fin 6) : sourceChunk .c4 69 b =
    source_69_data.getD b.val zero := by
  fin_cases b
  · exact source_69_0
  · exact source_69_1
  · exact source_69_2
  · exact source_69_3
  · exact source_69_4
  · exact source_69_5

private theorem source_69 : pack 2 (original .c4 69) = (⟨439051894959439329445197434976801258893161842015623807257615982629090561039287408365286942624443868622135972956589943319920543692317557275766068218122651828224, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 69 =
    (fun b => source_69_data.getD b.val zero) from funext source_69_chunks]
  decide +kernel

theorem orbit_c4_step_69 : checkStep 2 (original .c4) witness_c4 69 = true := by
  unfold checkStep
  rw [source_69]
  decide +kernel

private def source_70_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨51254183733566197083771438943680214854406637474907345513900178283127886353368454939460098642120814137052061515644564292007204679261005896361688540660937061909891719981170688, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_70_0 : sourceChunk .c4 70 0 =
    source_70_data.getD 0 zero := by decide +kernel

private theorem source_70_1 : sourceChunk .c4 70 1 =
    source_70_data.getD 1 zero := by decide +kernel

private theorem source_70_2 : sourceChunk .c4 70 2 =
    source_70_data.getD 2 zero := by decide +kernel

private theorem source_70_3 : sourceChunk .c4 70 3 =
    source_70_data.getD 3 zero := by decide +kernel

private theorem source_70_4 : sourceChunk .c4 70 4 =
    source_70_data.getD 4 zero := by decide +kernel

private theorem source_70_5 : sourceChunk .c4 70 5 =
    source_70_data.getD 5 zero := by decide +kernel

private theorem source_70_chunks (b : Fin 6) : sourceChunk .c4 70 b =
    source_70_data.getD b.val zero := by
  fin_cases b
  · exact source_70_0
  · exact source_70_1
  · exact source_70_2
  · exact source_70_3
  · exact source_70_4
  · exact source_70_5

private theorem source_70 : pack 2 (original .c4 70) = (⟨51254183733566197083771438943680214854406637474907345513900178283127886353368454939460098642120814137052061515644564292007204679261005896361688540660937061909891719981170688, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 70 =
    (fun b => source_70_data.getD b.val zero) from funext source_70_chunks]
  decide +kernel

theorem orbit_c4_step_70 : checkStep 2 (original .c4) witness_c4 70 = true := by
  unfold checkStep
  rw [source_70]
  decide +kernel

private def source_71_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨51254896089102022466487935153801725673546880880370724024313809308559838146794467793480166630347579449773242662689097502857301995740088576998579433440276116750460701892411392, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_71_0 : sourceChunk .c4 71 0 =
    source_71_data.getD 0 zero := by decide +kernel

private theorem source_71_1 : sourceChunk .c4 71 1 =
    source_71_data.getD 1 zero := by decide +kernel

private theorem source_71_2 : sourceChunk .c4 71 2 =
    source_71_data.getD 2 zero := by decide +kernel

private theorem source_71_3 : sourceChunk .c4 71 3 =
    source_71_data.getD 3 zero := by decide +kernel

private theorem source_71_4 : sourceChunk .c4 71 4 =
    source_71_data.getD 4 zero := by decide +kernel

private theorem source_71_5 : sourceChunk .c4 71 5 =
    source_71_data.getD 5 zero := by decide +kernel

private theorem source_71_chunks (b : Fin 6) : sourceChunk .c4 71 b =
    source_71_data.getD b.val zero := by
  fin_cases b
  · exact source_71_0
  · exact source_71_1
  · exact source_71_2
  · exact source_71_3
  · exact source_71_4
  · exact source_71_5

private theorem source_71 : pack 2 (original .c4 71) = (⟨51254896089102022466487935153801725673546880880370724024313809308559838146794467793480166630347579449773242662689097502857301995740088576998579433440276116750460701892411392, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c4 71 =
    (fun b => source_71_data.getD b.val zero) from funext source_71_chunks]
  decide +kernel

theorem orbit_c4_step_71 : checkStep 2 (original .c4) witness_c4 71 = true := by
  unfold checkStep
  rw [source_71]
  decide +kernel

end Brent.Paper2.Orbit
