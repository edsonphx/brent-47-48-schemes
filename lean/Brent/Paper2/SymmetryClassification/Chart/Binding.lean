import Brent.Paper2.SymmetryClassification.CatalogueTransport
import Brent.Paper2.SymmetryClassification.Rank.Soundness
import Brent.Paper2.SymmetryClassification.Chart.SurfaceAnchor
import Brent.Paper2.Rank.CheckBlocks

/-! A product-one scaling and a genuine term permutation certify
the chart bindings. Equality of fingerprints is never sufficient. -/
namespace Brent.Paper2.SymmetryClassification.Chart
open Brent.Paper2.Early.Catalogue18
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

theorem packed_normalized (rows : Array Nat) (c : Rat) :
    Rank.normalPoint Rat (Rank.packedPoint rows) c = normalized (unpack32 rows) c := by
  rw [Rank.packedPoint_binding]
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  all_goals
    rcases a with ⟨i,j⟩
    simp [Rank.normalPoint,normalized,fromCyc,ratCyc,cycRaw,ofTable,
      factorIndex,entryIndex,div_eq_mul_inv,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem scaling_equiv (A B : D) (l : Term48 → Fin 3 → Rat)
    (perm : Term48 → Term48) (hp : Function.Injective perm)
    (hl : ∀ s, l s 0 * l s 1 * l s 2 = 1)
    (hf : ∀ s m i j, cyc B (perm s) m i j = l s m * cyc A s m i j) :
    RawEquivalent (cyc A) (cyc B) 0 1 := by
  refine ⟨fun _ => 1,l,Equiv.ofBijective perm
      ⟨hp,Finite.injective_iff_surjective.mp hp⟩, ?_, ?_⟩
  · intro s
    rw [Fin.prod_univ_three]
    exact hl s
  · intro s m
    ext i j
    simpa [Matrix.smul_apply,smul_eq_mul] using hf s m i j

end Brent.Paper2.SymmetryClassification.Chart
