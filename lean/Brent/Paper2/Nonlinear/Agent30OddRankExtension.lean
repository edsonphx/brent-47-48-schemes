import Brent.Paper2.Nonlinear.Agent30OddRankActual

/-! The physical coefficient kernel is stable under arbitrary field
extensions of the ordered moving-root cover. In particular it can be
used without assuming the finite boundary quadratic splits in K. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankExtension
open scoped BigOperators
open Agent30OddRankSource Agent30OddRankActual Agent30OddRankPolynomial
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

theorem physical_kernel_extension {L : Type*} [Field L]
    (f : K →+* L) (v : Fin 448 → L)
    (hv : ∀ i, polyEquation (physical.map f) i ∣
      ∑ j : Fin 448,v j • polyRow (physical.map f) i j) : v=0 := by
  obtain ⟨a,he,hm⟩ := lift_data ()
  apply Agent30OddRankWitness.kernel (mark ()) (f.comp (emb ()))
    (f.injective.comp (emb_inj ())) a hm v
  intro i
  simp only [map_polyEquation,map_polyRow,← map_map,he]
  exact hv i

end
end Brent.Paper2.Nonlinear.Agent30OddRankExtension
