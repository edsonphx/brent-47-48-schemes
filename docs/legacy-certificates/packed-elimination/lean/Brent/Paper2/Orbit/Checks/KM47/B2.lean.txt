import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.KM47

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_48_data : Array Row := #[(⟨264879223078920, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_48_0 : sourceChunk .km47 48 0 =
    source_48_data.getD 0 zero := by decide +kernel

private theorem source_48_1 : sourceChunk .km47 48 1 =
    source_48_data.getD 1 zero := by decide +kernel

private theorem source_48_2 : sourceChunk .km47 48 2 =
    source_48_data.getD 2 zero := by decide +kernel

private theorem source_48_3 : sourceChunk .km47 48 3 =
    source_48_data.getD 3 zero := by decide +kernel

private theorem source_48_4 : sourceChunk .km47 48 4 =
    source_48_data.getD 4 zero := by decide +kernel

private theorem source_48_5 : sourceChunk .km47 48 5 =
    source_48_data.getD 5 zero := by decide +kernel

private theorem source_48_chunks (b : Fin 6) : sourceChunk .km47 48 b =
    source_48_data.getD b.val zero := by
  fin_cases b
  · exact source_48_0
  · exact source_48_1
  · exact source_48_2
  · exact source_48_3
  · exact source_48_4
  · exact source_48_5

private theorem source_48 : pack 2 (original .km47 48) = (⟨264879223078920, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 48 =
    (fun b => source_48_data.getD b.val zero) from funext source_48_chunks]
  decide +kernel

theorem orbit_km47_step_48 : checkStep 2 (original .km47) witness_km47 48 = true := by
  unfold checkStep
  rw [source_48]
  decide +kernel

private def source_49_data : Array Row := #[(⟨264883214876672, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_49_0 : sourceChunk .km47 49 0 =
    source_49_data.getD 0 zero := by decide +kernel

private theorem source_49_1 : sourceChunk .km47 49 1 =
    source_49_data.getD 1 zero := by decide +kernel

private theorem source_49_2 : sourceChunk .km47 49 2 =
    source_49_data.getD 2 zero := by decide +kernel

private theorem source_49_3 : sourceChunk .km47 49 3 =
    source_49_data.getD 3 zero := by decide +kernel

private theorem source_49_4 : sourceChunk .km47 49 4 =
    source_49_data.getD 4 zero := by decide +kernel

private theorem source_49_5 : sourceChunk .km47 49 5 =
    source_49_data.getD 5 zero := by decide +kernel

private theorem source_49_chunks (b : Fin 6) : sourceChunk .km47 49 b =
    source_49_data.getD b.val zero := by
  fin_cases b
  · exact source_49_0
  · exact source_49_1
  · exact source_49_2
  · exact source_49_3
  · exact source_49_4
  · exact source_49_5

private theorem source_49 : pack 2 (original .km47 49) = (⟨264883214876672, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 49 =
    (fun b => source_49_data.getD b.val zero) from funext source_49_chunks]
  decide +kernel

theorem orbit_km47_step_49 : checkStep 2 (original .km47) witness_km47 49 = true := by
  unfold checkStep
  rw [source_49]
  decide +kernel

private def source_50_data : Array Row := #[(⟨74561708858642585709749207040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_50_0 : sourceChunk .km47 50 0 =
    source_50_data.getD 0 zero := by decide +kernel

private theorem source_50_1 : sourceChunk .km47 50 1 =
    source_50_data.getD 1 zero := by decide +kernel

private theorem source_50_2 : sourceChunk .km47 50 2 =
    source_50_data.getD 2 zero := by decide +kernel

private theorem source_50_3 : sourceChunk .km47 50 3 =
    source_50_data.getD 3 zero := by decide +kernel

private theorem source_50_4 : sourceChunk .km47 50 4 =
    source_50_data.getD 4 zero := by decide +kernel

private theorem source_50_5 : sourceChunk .km47 50 5 =
    source_50_data.getD 5 zero := by decide +kernel

private theorem source_50_chunks (b : Fin 6) : sourceChunk .km47 50 b =
    source_50_data.getD b.val zero := by
  fin_cases b
  · exact source_50_0
  · exact source_50_1
  · exact source_50_2
  · exact source_50_3
  · exact source_50_4
  · exact source_50_5

private theorem source_50 : pack 2 (original .km47 50) = (⟨74561708858642585709749207040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 50 =
    (fun b => source_50_data.getD b.val zero) from funext source_50_chunks]
  decide +kernel

theorem orbit_km47_step_50 : checkStep 2 (original .km47) witness_km47 50 = true := by
  unfold checkStep
  rw [source_50]
  decide +kernel

private def source_51_data : Array Row := #[(⟨74562225470066397288880668672, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_51_0 : sourceChunk .km47 51 0 =
    source_51_data.getD 0 zero := by decide +kernel

private theorem source_51_1 : sourceChunk .km47 51 1 =
    source_51_data.getD 1 zero := by decide +kernel

private theorem source_51_2 : sourceChunk .km47 51 2 =
    source_51_data.getD 2 zero := by decide +kernel

private theorem source_51_3 : sourceChunk .km47 51 3 =
    source_51_data.getD 3 zero := by decide +kernel

private theorem source_51_4 : sourceChunk .km47 51 4 =
    source_51_data.getD 4 zero := by decide +kernel

private theorem source_51_5 : sourceChunk .km47 51 5 =
    source_51_data.getD 5 zero := by decide +kernel

private theorem source_51_chunks (b : Fin 6) : sourceChunk .km47 51 b =
    source_51_data.getD b.val zero := by
  fin_cases b
  · exact source_51_0
  · exact source_51_1
  · exact source_51_2
  · exact source_51_3
  · exact source_51_4
  · exact source_51_5

private theorem source_51 : pack 2 (original .km47 51) = (⟨74562225470066397288880668672, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 51 =
    (fun b => source_51_data.getD b.val zero) from funext source_51_chunks]
  decide +kernel

theorem orbit_km47_step_51 : checkStep 2 (original .km47) witness_km47 51 = true := by
  unfold checkStep
  rw [source_51]
  decide +kernel

private def source_52_data : Array Row := #[(⟨12544169178392216714673388976545731614605312, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_52_0 : sourceChunk .km47 52 0 =
    source_52_data.getD 0 zero := by decide +kernel

private theorem source_52_1 : sourceChunk .km47 52 1 =
    source_52_data.getD 1 zero := by decide +kernel

private theorem source_52_2 : sourceChunk .km47 52 2 =
    source_52_data.getD 2 zero := by decide +kernel

private theorem source_52_3 : sourceChunk .km47 52 3 =
    source_52_data.getD 3 zero := by decide +kernel

private theorem source_52_4 : sourceChunk .km47 52 4 =
    source_52_data.getD 4 zero := by decide +kernel

private theorem source_52_5 : sourceChunk .km47 52 5 =
    source_52_data.getD 5 zero := by decide +kernel

private theorem source_52_chunks (b : Fin 6) : sourceChunk .km47 52 b =
    source_52_data.getD b.val zero := by
  fin_cases b
  · exact source_52_0
  · exact source_52_1
  · exact source_52_2
  · exact source_52_3
  · exact source_52_4
  · exact source_52_5

private theorem source_52 : pack 2 (original .km47 52) = (⟨12544169178392216714673388976545731614605312, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 52 =
    (fun b => source_52_data.getD b.val zero) from funext source_52_chunks]
  decide +kernel

theorem orbit_km47_step_52 : checkStep 2 (original .km47) witness_km47 52 = true := by
  unfold checkStep
  rw [source_52]
  decide +kernel

private def source_53_data : Array Row := #[(⟨12544244540362377150136869648518921976807424, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_53_0 : sourceChunk .km47 53 0 =
    source_53_data.getD 0 zero := by decide +kernel

private theorem source_53_1 : sourceChunk .km47 53 1 =
    source_53_data.getD 1 zero := by decide +kernel

private theorem source_53_2 : sourceChunk .km47 53 2 =
    source_53_data.getD 2 zero := by decide +kernel

private theorem source_53_3 : sourceChunk .km47 53 3 =
    source_53_data.getD 3 zero := by decide +kernel

private theorem source_53_4 : sourceChunk .km47 53 4 =
    source_53_data.getD 4 zero := by decide +kernel

private theorem source_53_5 : sourceChunk .km47 53 5 =
    source_53_data.getD 5 zero := by decide +kernel

private theorem source_53_chunks (b : Fin 6) : sourceChunk .km47 53 b =
    source_53_data.getD b.val zero := by
  fin_cases b
  · exact source_53_0
  · exact source_53_1
  · exact source_53_2
  · exact source_53_3
  · exact source_53_4
  · exact source_53_5

private theorem source_53 : pack 2 (original .km47 53) = (⟨12544244540362377150136869648518921976807424, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 53 =
    (fun b => source_53_data.getD b.val zero) from funext source_53_chunks]
  decide +kernel

theorem orbit_km47_step_53 : checkStep 2 (original .km47) witness_km47 53 = true := by
  unfold checkStep
  rw [source_53]
  decide +kernel

private def source_54_data : Array Row := #[(⟨368373615658674704117969800356461966988000173930561142784, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_54_0 : sourceChunk .km47 54 0 =
    source_54_data.getD 0 zero := by decide +kernel

private theorem source_54_1 : sourceChunk .km47 54 1 =
    source_54_data.getD 1 zero := by decide +kernel

private theorem source_54_2 : sourceChunk .km47 54 2 =
    source_54_data.getD 2 zero := by decide +kernel

private theorem source_54_3 : sourceChunk .km47 54 3 =
    source_54_data.getD 3 zero := by decide +kernel

private theorem source_54_4 : sourceChunk .km47 54 4 =
    source_54_data.getD 4 zero := by decide +kernel

private theorem source_54_5 : sourceChunk .km47 54 5 =
    source_54_data.getD 5 zero := by decide +kernel

private theorem source_54_chunks (b : Fin 6) : sourceChunk .km47 54 b =
    source_54_data.getD b.val zero := by
  fin_cases b
  · exact source_54_0
  · exact source_54_1
  · exact source_54_2
  · exact source_54_3
  · exact source_54_4
  · exact source_54_5

private theorem source_54 : pack 2 (original .km47 54) = (⟨368373615658674704117969800356461966988000173930561142784, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 54 =
    (fun b => source_54_data.getD b.val zero) from funext source_54_chunks]
  decide +kernel

theorem orbit_km47_step_54 : checkStep 2 (original .km47) witness_km47 54 = true := by
  unfold checkStep
  rw [source_54]
  decide +kernel

private def source_55_data : Array Row := #[(⟨368374742453400416454037601692261594266562571218874007552, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_55_0 : sourceChunk .km47 55 0 =
    source_55_data.getD 0 zero := by decide +kernel

private theorem source_55_1 : sourceChunk .km47 55 1 =
    source_55_data.getD 1 zero := by decide +kernel

private theorem source_55_2 : sourceChunk .km47 55 2 =
    source_55_data.getD 2 zero := by decide +kernel

private theorem source_55_3 : sourceChunk .km47 55 3 =
    source_55_data.getD 3 zero := by decide +kernel

private theorem source_55_4 : sourceChunk .km47 55 4 =
    source_55_data.getD 4 zero := by decide +kernel

private theorem source_55_5 : sourceChunk .km47 55 5 =
    source_55_data.getD 5 zero := by decide +kernel

private theorem source_55_chunks (b : Fin 6) : sourceChunk .km47 55 b =
    source_55_data.getD b.val zero := by
  fin_cases b
  · exact source_55_0
  · exact source_55_1
  · exact source_55_2
  · exact source_55_3
  · exact source_55_4
  · exact source_55_5

private theorem source_55 : pack 2 (original .km47 55) = (⟨368374742453400416454037601692261594266562571218874007552, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 55 =
    (fun b => source_55_data.getD b.val zero) from funext source_55_chunks]
  decide +kernel

theorem orbit_km47_step_55 : checkStep 2 (original .km47) witness_km47 55 = true := by
  unfold checkStep
  rw [source_55]
  decide +kernel

private def source_56_data : Array Row := #[(⟨858404702127335290067226151175297004992176620623643059724437706822909952, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_56_0 : sourceChunk .km47 56 0 =
    source_56_data.getD 0 zero := by decide +kernel

private theorem source_56_1 : sourceChunk .km47 56 1 =
    source_56_data.getD 1 zero := by decide +kernel

private theorem source_56_2 : sourceChunk .km47 56 2 =
    source_56_data.getD 2 zero := by decide +kernel

private theorem source_56_3 : sourceChunk .km47 56 3 =
    source_56_data.getD 3 zero := by decide +kernel

private theorem source_56_4 : sourceChunk .km47 56 4 =
    source_56_data.getD 4 zero := by decide +kernel

private theorem source_56_5 : sourceChunk .km47 56 5 =
    source_56_data.getD 5 zero := by decide +kernel

private theorem source_56_chunks (b : Fin 6) : sourceChunk .km47 56 b =
    source_56_data.getD b.val zero := by
  fin_cases b
  · exact source_56_0
  · exact source_56_1
  · exact source_56_2
  · exact source_56_3
  · exact source_56_4
  · exact source_56_5

private theorem source_56 : pack 2 (original .km47 56) = (⟨858404702127335290067226151175297004992176620623643059724437706822909952, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 56 =
    (fun b => source_56_data.getD b.val zero) from funext source_56_chunks]
  decide +kernel

theorem orbit_km47_step_56 : checkStep 2 (original .km47) witness_km47 56 = true := by
  unfold checkStep
  rw [source_56]
  decide +kernel

private def source_57_data : Array Row := #[(⟨858415098591245665772273606004742733628434785584574867164310552684003328, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_57_0 : sourceChunk .km47 57 0 =
    source_57_data.getD 0 zero := by decide +kernel

private theorem source_57_1 : sourceChunk .km47 57 1 =
    source_57_data.getD 1 zero := by decide +kernel

private theorem source_57_2 : sourceChunk .km47 57 2 =
    source_57_data.getD 2 zero := by decide +kernel

private theorem source_57_3 : sourceChunk .km47 57 3 =
    source_57_data.getD 3 zero := by decide +kernel

private theorem source_57_4 : sourceChunk .km47 57 4 =
    source_57_data.getD 4 zero := by decide +kernel

private theorem source_57_5 : sourceChunk .km47 57 5 =
    source_57_data.getD 5 zero := by decide +kernel

private theorem source_57_chunks (b : Fin 6) : sourceChunk .km47 57 b =
    source_57_data.getD b.val zero := by
  fin_cases b
  · exact source_57_0
  · exact source_57_1
  · exact source_57_2
  · exact source_57_3
  · exact source_57_4
  · exact source_57_5

private theorem source_57 : pack 2 (original .km47 57) = (⟨858415098591245665772273606004742733628434785584574867164310552684003328, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 57 =
    (fun b => source_57_data.getD b.val zero) from funext source_57_chunks]
  decide +kernel

theorem orbit_km47_step_57 : checkStep 2 (original .km47) witness_km47 57 = true := by
  unfold checkStep
  rw [source_57]
  decide +kernel

private def source_58_data : Array Row := #[(⟨124330809145868694002839135320544329403372003144313173609731205738086468256100767498240, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_58_0 : sourceChunk .km47 58 0 =
    source_58_data.getD 0 zero := by decide +kernel

private theorem source_58_1 : sourceChunk .km47 58 1 =
    source_58_data.getD 1 zero := by decide +kernel

private theorem source_58_2 : sourceChunk .km47 58 2 =
    source_58_data.getD 2 zero := by decide +kernel

private theorem source_58_3 : sourceChunk .km47 58 3 =
    source_58_data.getD 3 zero := by decide +kernel

private theorem source_58_4 : sourceChunk .km47 58 4 =
    source_58_data.getD 4 zero := by decide +kernel

private theorem source_58_5 : sourceChunk .km47 58 5 =
    source_58_data.getD 5 zero := by decide +kernel

private theorem source_58_chunks (b : Fin 6) : sourceChunk .km47 58 b =
    source_58_data.getD b.val zero := by
  fin_cases b
  · exact source_58_0
  · exact source_58_1
  · exact source_58_2
  · exact source_58_3
  · exact source_58_4
  · exact source_58_5

private theorem source_58 : pack 2 (original .km47 58) = (⟨124330809145868694002839135320544329403372003144313173609731205738086468256100767498240, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 58 =
    (fun b => source_58_data.getD b.val zero) from funext source_58_chunks]
  decide +kernel

theorem orbit_km47_step_58 : checkStep 2 (original .km47) witness_km47 58 = true := by
  unfold checkStep
  rw [source_58]
  decide +kernel

private def source_59_data : Array Row := #[(⟨124334061239064979801510228451390164033694004640126248540997606428994320501292411125760, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_59_0 : sourceChunk .km47 59 0 =
    source_59_data.getD 0 zero := by decide +kernel

private theorem source_59_1 : sourceChunk .km47 59 1 =
    source_59_data.getD 1 zero := by decide +kernel

private theorem source_59_2 : sourceChunk .km47 59 2 =
    source_59_data.getD 2 zero := by decide +kernel

private theorem source_59_3 : sourceChunk .km47 59 3 =
    source_59_data.getD 3 zero := by decide +kernel

private theorem source_59_4 : sourceChunk .km47 59 4 =
    source_59_data.getD 4 zero := by decide +kernel

private theorem source_59_5 : sourceChunk .km47 59 5 =
    source_59_data.getD 5 zero := by decide +kernel

private theorem source_59_chunks (b : Fin 6) : sourceChunk .km47 59 b =
    source_59_data.getD b.val zero := by
  fin_cases b
  · exact source_59_0
  · exact source_59_1
  · exact source_59_2
  · exact source_59_3
  · exact source_59_4
  · exact source_59_5

private theorem source_59 : pack 2 (original .km47 59) = (⟨124334061239064979801510228451390164033694004640126248540997606428994320501292411125760, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 59 =
    (fun b => source_59_data.getD b.val zero) from funext source_59_chunks]
  decide +kernel

theorem orbit_km47_step_59 : checkStep 2 (original .km47) witness_km47 59 = true := by
  unfold checkStep
  rw [source_59]
  decide +kernel

private def source_60_data : Array Row := #[(⟨49225957230342552752959291761950609455236272962494286834616004956529910912679237440770018432086179840, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_60_0 : sourceChunk .km47 60 0 =
    source_60_data.getD 0 zero := by decide +kernel

private theorem source_60_1 : sourceChunk .km47 60 1 =
    source_60_data.getD 1 zero := by decide +kernel

private theorem source_60_2 : sourceChunk .km47 60 2 =
    source_60_data.getD 2 zero := by decide +kernel

private theorem source_60_3 : sourceChunk .km47 60 3 =
    source_60_data.getD 3 zero := by decide +kernel

private theorem source_60_4 : sourceChunk .km47 60 4 =
    source_60_data.getD 4 zero := by decide +kernel

private theorem source_60_5 : sourceChunk .km47 60 5 =
    source_60_data.getD 5 zero := by decide +kernel

private theorem source_60_chunks (b : Fin 6) : sourceChunk .km47 60 b =
    source_60_data.getD b.val zero := by
  fin_cases b
  · exact source_60_0
  · exact source_60_1
  · exact source_60_2
  · exact source_60_3
  · exact source_60_4
  · exact source_60_5

private theorem source_60 : pack 2 (original .km47 60) = (⟨49225957230342552752959291761950609455236272962494286834616004956529910912679237440770018432086179840, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 60 =
    (fun b => source_60_data.getD b.val zero) from funext source_60_chunks]
  decide +kernel

theorem orbit_km47_step_60 : checkStep 2 (original .km47) witness_km47 60 = true := by
  unfold checkStep
  rw [source_60]
  decide +kernel

private def source_61_data : Array Row := #[(⟨49226080918657776788870828460405698250575867467392283131848659520318960598373163745633983711429001216, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_61_0 : sourceChunk .km47 61 0 =
    source_61_data.getD 0 zero := by decide +kernel

private theorem source_61_1 : sourceChunk .km47 61 1 =
    source_61_data.getD 1 zero := by decide +kernel

private theorem source_61_2 : sourceChunk .km47 61 2 =
    source_61_data.getD 2 zero := by decide +kernel

private theorem source_61_3 : sourceChunk .km47 61 3 =
    source_61_data.getD 3 zero := by decide +kernel

private theorem source_61_4 : sourceChunk .km47 61 4 =
    source_61_data.getD 4 zero := by decide +kernel

private theorem source_61_5 : sourceChunk .km47 61 5 =
    source_61_data.getD 5 zero := by decide +kernel

private theorem source_61_chunks (b : Fin 6) : sourceChunk .km47 61 b =
    source_61_data.getD b.val zero := by
  fin_cases b
  · exact source_61_0
  · exact source_61_1
  · exact source_61_2
  · exact source_61_3
  · exact source_61_4
  · exact source_61_5

private theorem source_61 : pack 2 (original .km47 61) = (⟨49226080918657776788870828460405698250575867467392283131848659520318960598373163745633983711429001216, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 61 =
    (fun b => source_61_data.getD b.val zero) from funext source_61_chunks]
  decide +kernel

theorem orbit_km47_step_61 : checkStep 2 (original .km47) witness_km47 61 = true := by
  unfold checkStep
  rw [source_61]
  decide +kernel

private def source_62_data : Array Row := #[(⟨48294496003208903290144849174757079746997981034122130596281014989531762222322220384775170948669028433920, 0⟩ : Row), (⟨2308711300569989016344475005867789871391390972878834765700095316655022760048664684262554663372163025828513358807040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_62_0 : sourceChunk .km47 62 0 =
    source_62_data.getD 0 zero := by decide +kernel

private theorem source_62_1 : sourceChunk .km47 62 1 =
    source_62_data.getD 1 zero := by decide +kernel

private theorem source_62_2 : sourceChunk .km47 62 2 =
    source_62_data.getD 2 zero := by decide +kernel

private theorem source_62_3 : sourceChunk .km47 62 3 =
    source_62_data.getD 3 zero := by decide +kernel

private theorem source_62_4 : sourceChunk .km47 62 4 =
    source_62_data.getD 4 zero := by decide +kernel

private theorem source_62_5 : sourceChunk .km47 62 5 =
    source_62_data.getD 5 zero := by decide +kernel

private theorem source_62_chunks (b : Fin 6) : sourceChunk .km47 62 b =
    source_62_data.getD b.val zero := by
  fin_cases b
  · exact source_62_0
  · exact source_62_1
  · exact source_62_2
  · exact source_62_3
  · exact source_62_4
  · exact source_62_5

private theorem source_62 : pack 2 (original .km47 62) = (⟨2308711300618283512347683909157934720566148052625832746734217447251303775038196446484876883756938196777182387240960, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 62 =
    (fun b => source_62_data.getD b.val zero) from funext source_62_chunks]
  decide +kernel

theorem orbit_km47_step_62 : checkStep 2 (original .km47) witness_km47 62 = true := by
  unfold checkStep
  rw [source_62]
  decide +kernel

private def source_63_data : Array Row := #[(⟨4715433154475587027871847760741090750277737617729985990404482653779513433237924765391958145194418411556306944, 0⟩ : Row), (⟨2308711300569989016344475005867789871391390972878834765700095316655022760048664684262554663372163025828513358807040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_63_0 : sourceChunk .km47 63 0 =
    source_63_data.getD 0 zero := by decide +kernel

private theorem source_63_1 : sourceChunk .km47 63 1 =
    source_63_data.getD 1 zero := by decide +kernel

private theorem source_63_2 : sourceChunk .km47 63 2 =
    source_63_data.getD 2 zero := by decide +kernel

private theorem source_63_3 : sourceChunk .km47 63 3 =
    source_63_data.getD 3 zero := by decide +kernel

private theorem source_63_4 : sourceChunk .km47 63 4 =
    source_63_data.getD 4 zero := by decide +kernel

private theorem source_63_5 : sourceChunk .km47 63 5 =
    source_63_data.getD 5 zero := by decide +kernel

private theorem source_63_chunks (b : Fin 6) : sourceChunk .km47 63 b =
    source_63_data.getD b.val zero := by
  fin_cases b
  · exact source_63_0
  · exact source_63_1
  · exact source_63_2
  · exact source_63_3
  · exact source_63_4
  · exact source_63_5

private theorem source_63 : pack 2 (original .km47 63) = (⟨2308716016003143491931502877715550612482141250616452495686085721137676539562097922187320055330308220246924915113984, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 63 =
    (fun b => source_63_data.getD b.val zero) from funext source_63_chunks]
  decide +kernel

theorem orbit_km47_step_63 : checkStep 2 (original .km47) witness_km47 63 = true := by
  unfold checkStep
  rw [source_63]
  decide +kernel

private def source_64_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨4073373996055703408163016800646263794453933091453749241399256724191506117433794066259140888686656932215663316297545726585621970944, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_64_0 : sourceChunk .km47 64 0 =
    source_64_data.getD 0 zero := by decide +kernel

private theorem source_64_1 : sourceChunk .km47 64 1 =
    source_64_data.getD 1 zero := by decide +kernel

private theorem source_64_2 : sourceChunk .km47 64 2 =
    source_64_data.getD 2 zero := by decide +kernel

private theorem source_64_3 : sourceChunk .km47 64 3 =
    source_64_data.getD 3 zero := by decide +kernel

private theorem source_64_4 : sourceChunk .km47 64 4 =
    source_64_data.getD 4 zero := by decide +kernel

private theorem source_64_5 : sourceChunk .km47 64 5 =
    source_64_data.getD 5 zero := by decide +kernel

private theorem source_64_chunks (b : Fin 6) : sourceChunk .km47 64 b =
    source_64_data.getD b.val zero := by
  fin_cases b
  · exact source_64_0
  · exact source_64_1
  · exact source_64_2
  · exact source_64_3
  · exact source_64_4
  · exact source_64_5

private theorem source_64 : pack 2 (original .km47 64) = (⟨4073373996055703408163016800646263794453933091453749241399256724191506117433794066259140888686656932215663316297545726585621970944, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 64 =
    (fun b => source_64_data.getD b.val zero) from funext source_64_chunks]
  decide +kernel

theorem orbit_km47_step_64 : checkStep 2 (original .km47) witness_km47 64 = true := by
  unfold checkStep
  rw [source_64]
  decide +kernel

private def source_65_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨4073383126043577562162558998203484728389431013890947174868804473788751260864843059617614110018659606575441198554848027637297709056, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_65_0 : sourceChunk .km47 65 0 =
    source_65_data.getD 0 zero := by decide +kernel

private theorem source_65_1 : sourceChunk .km47 65 1 =
    source_65_data.getD 1 zero := by decide +kernel

private theorem source_65_2 : sourceChunk .km47 65 2 =
    source_65_data.getD 2 zero := by decide +kernel

private theorem source_65_3 : sourceChunk .km47 65 3 =
    source_65_data.getD 3 zero := by decide +kernel

private theorem source_65_4 : sourceChunk .km47 65 4 =
    source_65_data.getD 4 zero := by decide +kernel

private theorem source_65_5 : sourceChunk .km47 65 5 =
    source_65_data.getD 5 zero := by decide +kernel

private theorem source_65_chunks (b : Fin 6) : sourceChunk .km47 65 b =
    source_65_data.getD b.val zero := by
  fin_cases b
  · exact source_65_0
  · exact source_65_1
  · exact source_65_2
  · exact source_65_3
  · exact source_65_4
  · exact source_65_5

private theorem source_65 : pack 2 (original .km47 65) = (⟨4073383126043577562162558998203484728389431013890947174868804473788751260864843059617614110018659606575441198554848027637297709056, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 65 =
    (fun b => source_65_data.getD b.val zero) from funext source_65_chunks]
  decide +kernel

theorem orbit_km47_step_65 : checkStep 2 (original .km47) witness_km47 65 = true := by
  unfold checkStep
  rw [source_65]
  decide +kernel

private def source_66_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨4572874286691844620789263642897066482611003617258132916250068624441962214453372526822842096580048772313748978816416636495904961824779319377920, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_66_0 : sourceChunk .km47 66 0 =
    source_66_data.getD 0 zero := by decide +kernel

private theorem source_66_1 : sourceChunk .km47 66 1 =
    source_66_data.getD 1 zero := by decide +kernel

private theorem source_66_2 : sourceChunk .km47 66 2 =
    source_66_data.getD 2 zero := by decide +kernel

private theorem source_66_3 : sourceChunk .km47 66 3 =
    source_66_data.getD 3 zero := by decide +kernel

private theorem source_66_4 : sourceChunk .km47 66 4 =
    source_66_data.getD 4 zero := by decide +kernel

private theorem source_66_5 : sourceChunk .km47 66 5 =
    source_66_data.getD 5 zero := by decide +kernel

private theorem source_66_chunks (b : Fin 6) : sourceChunk .km47 66 b =
    source_66_data.getD b.val zero := by
  fin_cases b
  · exact source_66_0
  · exact source_66_1
  · exact source_66_2
  · exact source_66_3
  · exact source_66_4
  · exact source_66_5

private theorem source_66 : pack 2 (original .km47 66) = (⟨4572874286691844620789263642897066482611003617258132916250068624441962214453372526822842096580048772313748978816416636495904961824779319377920, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 66 =
    (fun b => source_66_data.getD b.val zero) from funext source_66_chunks]
  decide +kernel

theorem orbit_km47_step_66 : checkStep 2 (original .km47) witness_km47 66 = true := by
  unfold checkStep
  rw [source_66]
  decide +kernel

private def source_67_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨4606128905154638647251189779262133327146705213719918197478402223659339922385818340284047862302718891543754298785924479195996879252271455535104, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_67_0 : sourceChunk .km47 67 0 =
    source_67_data.getD 0 zero := by decide +kernel

private theorem source_67_1 : sourceChunk .km47 67 1 =
    source_67_data.getD 1 zero := by decide +kernel

private theorem source_67_2 : sourceChunk .km47 67 2 =
    source_67_data.getD 2 zero := by decide +kernel

private theorem source_67_3 : sourceChunk .km47 67 3 =
    source_67_data.getD 3 zero := by decide +kernel

private theorem source_67_4 : sourceChunk .km47 67 4 =
    source_67_data.getD 4 zero := by decide +kernel

private theorem source_67_5 : sourceChunk .km47 67 5 =
    source_67_data.getD 5 zero := by decide +kernel

private theorem source_67_chunks (b : Fin 6) : sourceChunk .km47 67 b =
    source_67_data.getD b.val zero := by
  fin_cases b
  · exact source_67_0
  · exact source_67_1
  · exact source_67_2
  · exact source_67_3
  · exact source_67_4
  · exact source_67_5

private theorem source_67 : pack 2 (original .km47 67) = (⟨4606128905154638647251189779262133327146705213719918197478402223659339922385818340284047862302718891543754298785924479195996879252271455535104, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 67 =
    (fun b => source_67_data.getD b.val zero) from funext source_67_chunks]
  decide +kernel

theorem orbit_km47_step_67 : checkStep 2 (original .km47) witness_km47 67 = true := by
  unfold checkStep
  rw [source_67]
  decide +kernel

private def source_68_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨103052411813472211617797477034905244601970451638804425462961902426041012868272895274728005755774688735965900431374587336228359980191395878520113109333585166336, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_68_0 : sourceChunk .km47 68 0 =
    source_68_data.getD 0 zero := by decide +kernel

private theorem source_68_1 : sourceChunk .km47 68 1 =
    source_68_data.getD 1 zero := by decide +kernel

private theorem source_68_2 : sourceChunk .km47 68 2 =
    source_68_data.getD 2 zero := by decide +kernel

private theorem source_68_3 : sourceChunk .km47 68 3 =
    source_68_data.getD 3 zero := by decide +kernel

private theorem source_68_4 : sourceChunk .km47 68 4 =
    source_68_data.getD 4 zero := by decide +kernel

private theorem source_68_5 : sourceChunk .km47 68 5 =
    source_68_data.getD 5 zero := by decide +kernel

private theorem source_68_chunks (b : Fin 6) : sourceChunk .km47 68 b =
    source_68_data.getD b.val zero := by
  fin_cases b
  · exact source_68_0
  · exact source_68_1
  · exact source_68_2
  · exact source_68_3
  · exact source_68_4
  · exact source_68_5

private theorem source_68 : pack 2 (original .km47 68) = (⟨103052411813472211617797477034905244601970451638804425462961902426041012868272895274728005755774688735965900431374587336228359980191395878520113109333585166336, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 68 =
    (fun b => source_68_data.getD b.val zero) from funext source_68_chunks]
  decide +kernel

theorem orbit_km47_step_68 : checkStep 2 (original .km47) witness_km47 68 = true := by
  unfold checkStep
  rw [source_68]
  decide +kernel

private def source_69_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨103055653020001357468303869821483060814141941213319101768399529743017025025628809517385019333715364701448193705629871345249764782604837365500923019002174767104, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_69_0 : sourceChunk .km47 69 0 =
    source_69_data.getD 0 zero := by decide +kernel

private theorem source_69_1 : sourceChunk .km47 69 1 =
    source_69_data.getD 1 zero := by decide +kernel

private theorem source_69_2 : sourceChunk .km47 69 2 =
    source_69_data.getD 2 zero := by decide +kernel

private theorem source_69_3 : sourceChunk .km47 69 3 =
    source_69_data.getD 3 zero := by decide +kernel

private theorem source_69_4 : sourceChunk .km47 69 4 =
    source_69_data.getD 4 zero := by decide +kernel

private theorem source_69_5 : sourceChunk .km47 69 5 =
    source_69_data.getD 5 zero := by decide +kernel

private theorem source_69_chunks (b : Fin 6) : sourceChunk .km47 69 b =
    source_69_data.getD b.val zero := by
  fin_cases b
  · exact source_69_0
  · exact source_69_1
  · exact source_69_2
  · exact source_69_3
  · exact source_69_4
  · exact source_69_5

private theorem source_69 : pack 2 (original .km47 69) = (⟨103055653020001357468303869821483060814141941213319101768399529743017025025628809517385019333715364701448193705629871345249764782604837365500923019002174767104, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 69 =
    (fun b => source_69_data.getD b.val zero) from funext source_69_chunks]
  decide +kernel

theorem orbit_km47_step_69 : checkStep 2 (original .km47) witness_km47 69 = true := by
  unfold checkStep
  rw [source_69]
  decide +kernel

private def source_70_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨116298426085100183828493024520858709545570237071900907088161940001609456417321194058154676311202348854999445787807987008684738694005045716187210877767753367353445831938146304, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_70_0 : sourceChunk .km47 70 0 =
    source_70_data.getD 0 zero := by decide +kernel

private theorem source_70_1 : sourceChunk .km47 70 1 =
    source_70_data.getD 1 zero := by decide +kernel

private theorem source_70_2 : sourceChunk .km47 70 2 =
    source_70_data.getD 2 zero := by decide +kernel

private theorem source_70_3 : sourceChunk .km47 70 3 =
    source_70_data.getD 3 zero := by decide +kernel

private theorem source_70_4 : sourceChunk .km47 70 4 =
    source_70_data.getD 4 zero := by decide +kernel

private theorem source_70_5 : sourceChunk .km47 70 5 =
    source_70_data.getD 5 zero := by decide +kernel

private theorem source_70_chunks (b : Fin 6) : sourceChunk .km47 70 b =
    source_70_data.getD b.val zero := by
  fin_cases b
  · exact source_70_0
  · exact source_70_1
  · exact source_70_2
  · exact source_70_3
  · exact source_70_4
  · exact source_70_5

private theorem source_70 : pack 2 (original .km47 70) = (⟨116298426085100183828493024520858709545570237071900907088161940001609456417321194058154676311202348854999445787807987008684738694005045716187210877767753367353445831938146304, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 70 =
    (fun b => source_70_data.getD b.val zero) from funext source_70_chunks]
  decide +kernel

theorem orbit_km47_step_70 : checkStep 2 (original .km47) witness_km47 70 = true := by
  unfold checkStep
  rw [source_70]
  decide +kernel

private def source_71_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨116301287133336513217887101820338364384245530384825714245629427362309814334535921445493902742574351135558923422811737111229825137316177579343143705220914517107478194022252544, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_71_0 : sourceChunk .km47 71 0 =
    source_71_data.getD 0 zero := by decide +kernel

private theorem source_71_1 : sourceChunk .km47 71 1 =
    source_71_data.getD 1 zero := by decide +kernel

private theorem source_71_2 : sourceChunk .km47 71 2 =
    source_71_data.getD 2 zero := by decide +kernel

private theorem source_71_3 : sourceChunk .km47 71 3 =
    source_71_data.getD 3 zero := by decide +kernel

private theorem source_71_4 : sourceChunk .km47 71 4 =
    source_71_data.getD 4 zero := by decide +kernel

private theorem source_71_5 : sourceChunk .km47 71 5 =
    source_71_data.getD 5 zero := by decide +kernel

private theorem source_71_chunks (b : Fin 6) : sourceChunk .km47 71 b =
    source_71_data.getD b.val zero := by
  fin_cases b
  · exact source_71_0
  · exact source_71_1
  · exact source_71_2
  · exact source_71_3
  · exact source_71_4
  · exact source_71_5

private theorem source_71 : pack 2 (original .km47 71) = (⟨116301287133336513217887101820338364384245530384825714245629427362309814334535921445493902742574351135558923422811737111229825137316177579343143705220914517107478194022252544, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .km47 71 =
    (fun b => source_71_data.getD b.val zero) from funext source_71_chunks]
  decide +kernel

theorem orbit_km47_step_71 : checkStep 2 (original .km47) witness_km47 71 = true := by
  unfold checkStep
  rw [source_71]
  decide +kernel

end Brent.Paper2.Orbit
