import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.ExactRank
import Brent.Paper2.SymmetryClassification.Rank.Orbit

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
open Brent.Paper2.Orbit Brent.Paper2.BinaryScheme

theorem orbit_rank_rat :
    Module.finrank Rat (Submodule.span Rat
      (Set.range (coefficient (normalPoint Rat point 1024)))) = 141 :=
  actual_orbit_rank point 1024 (by norm_num) dir tail
    (full_kernel_rank_rat point dir tail ker_rank_mod3)

theorem orbit_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      (Set.range (coefficient (normalPoint (ZMod 3) point 1024)))) = 141 :=
  actual_orbit_rank point 1024 (by decide) dir tail ker_rank_mod3

theorem orbit_kernel_rat :
    Module.finrank Rat (LinearMap.ker
      (orbitDifferential (normalPoint Rat point 1024))) = 3 :=
  actual_orbit_kernel_dimension point 1024 (by norm_num) dir tail
    (full_kernel_rank_rat point dir tail ker_rank_mod3)

theorem solves_rat : (normalPoint Rat point 1024).Solves :=
  normalPoint_solves Rat point 1024 (by norm_num) tensor_exact

theorem solves_mod3 : (normalPoint (ZMod 3) point 1024).Solves :=
  normalPoint_solves (ZMod 3) point 1024 (by decide) tensor_exact

theorem raw_table_binding : point =
    ofTable Brent.Paper2.SymmetryClassification.AgarwalReplacement.table :=
  packedPoint_binding Brent.Paper2.SymmetryClassification.AgarwalReplacement.rawRows

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
