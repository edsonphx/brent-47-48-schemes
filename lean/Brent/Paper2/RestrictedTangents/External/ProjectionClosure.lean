import Brent.Paper2.RestrictedTangents.External.CoreRelations
import Brent.Paper2.RestrictedTangents.External.QuarterProjection0
import Brent.Paper2.RestrictedTangents.External.QuarterProjection1
import Brent.Paper2.RestrictedTangents.External.QuarterProjection2
import Brent.Paper2.RestrictedTangents.External.QuarterProjection3
import Brent.Paper2.RestrictedTangents.External.TwoProjection0
import Brent.Paper2.RestrictedTangents.External.TwoProjection1
import Brent.Paper2.RestrictedTangents.External.TwoProjection2
import Brent.Paper2.RestrictedTangents.External.TwoProjection3

/-! Compose the checked combinatorial cover and the 144 small rank
certificates. This theorem is about the archived coefficient space;
the full Brent-kernel binding is intentionally a separate obligation. -/
namespace Brent.Paper2.RestrictedTangents.External

def quartetAt (i : Fin 4) (q : Fin 18) : Finset (Fin 48) :=
  (quartets i).getD q.val ∅

theorem quartet_list (i : Fin 4) :
    List.ofFn (quartetAt i) = quartets i := by
  fin_cases i <;> decide +kernel

theorem exists_quartet_index (i : Fin 4) (F : Finset (Fin 48))
    (h : F ∈ quartets i) : ∃ q : Fin 18, quartetAt i q = F := by
  rw [← quartet_list i] at h
  exact List.mem_ofFn.mp h

namespace QuarterCover

theorem indexed_rank (i : Fin 4) (q : Fin 18) :
    51 ≤ (projection QuarterBasis.vector (quartetAt i q)).rank := by
  fin_cases i
  · exact QuarterProjection0.all_ranks q
  · exact QuarterProjection1.all_ranks q
  · exact QuarterProjection2.all_ranks q
  · exact QuarterProjection3.all_ranks q

theorem rank_of_mem (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) :
    51 ≤ (projection QuarterBasis.vector F).rank := by
  obtain ⟨q,rfl⟩ := exists_quartet_index i F hF
  exact indexed_rank i q

theorem stationary_forces_zero (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) (a : Fin 55 → F3)
    (hzero : ∀ x, coordinateTerm x ∈ F → expand QuarterBasis.vector a x = 0) :
    ∀ x, coordinateTerm x ∈ externalTerms → expand QuarterBasis.vector a x = 0 :=
  stationary_forces_external_zero QuarterBasis.vector
    ((quartet_shape i F hF).2.trans (line_external i))
    (rank_of_mem i F hF) QuarterCore.external_rank_le a hzero

end QuarterCover

namespace TwoCover

theorem indexed_rank (i : Fin 4) (q : Fin 18) :
    51 ≤ (projection TwoBasis.vector (quartetAt i q)).rank := by
  fin_cases i
  · exact TwoProjection0.all_ranks q
  · exact TwoProjection1.all_ranks q
  · exact TwoProjection2.all_ranks q
  · exact TwoProjection3.all_ranks q

theorem rank_of_mem (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) :
    51 ≤ (projection TwoBasis.vector F).rank := by
  obtain ⟨q,rfl⟩ := exists_quartet_index i F hF
  exact indexed_rank i q

theorem stationary_forces_zero (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) (a : Fin 55 → F3)
    (hzero : ∀ x, coordinateTerm x ∈ F → expand TwoBasis.vector a x = 0) :
    ∀ x, coordinateTerm x ∈ externalTerms → expand TwoBasis.vector a x = 0 :=
  stationary_forces_external_zero TwoBasis.vector
    ((quartet_shape i F hF).2.trans (line_external i))
    (rank_of_mem i F hF) TwoCore.external_rank_le a hzero

end TwoCover

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.QuarterCover.stationary_forces_zero
#print axioms Brent.Paper2.RestrictedTangents.External.TwoCover.stationary_forces_zero
