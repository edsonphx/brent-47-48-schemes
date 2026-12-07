import Brent.Paper2.Early.Catalogue18.T204

/-! Original source data and maps agree definitionally with T204.
All four exported certificate results share the same kernel proofs. -/
namespace Brent.Paper2.Early.Catalogue18.T204_24ALT_composed
open Brent.Paper2 Brent.Paper2.Early.Catalogue18

abbrev table : Array Int := T204.table
abbrev G : Fin 3 → M := T204.G
abbrev Gi (m : Fin 3) : M := T204.Gi m
abbrev perm : Fin 48 → Fin 48 := T204.perm
abbrev scale : Fin 48 → Fin 3 → ℚ := T204.scale

theorem left_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (Gi m * G m) i j = (1 : M) i j := T204.left_entries
theorem right_entries : ∀ m : Fin 3, ∀ i j : Fin 4, (G m * Gi m) i j = (1 : M) i j := T204.right_entries
theorem perm_injective : Function.Injective perm := T204.perm_injective
theorem scale_product : ∀ s : Fin 48, scale s 0 * scale s 1 * scale s 2 = 4 / 16 := T204.scale_product

theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
    (scale s m • (G m * cycRaw dps48Table s (m + 1))) i j =
      (cycRaw table (perm s) m * G (m + 1)) i j := T204.gauge_entries

theorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) 1 (4 / 16) := T204.raw

theorem equivalent :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) 4) 1 1 := T204.equivalent

end Brent.Paper2.Early.Catalogue18.T204_24ALT_composed
