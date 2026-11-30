import Brent.Formal.FormalInverse
import Brent.Formal.PowerSeriesDimension
import Brent.Paper2.PrimeImages

/-! A formal family of full differential rank yields a surjection
from its completed ambient coordinate ring onto the entire
parameter ring. This is stronger than an injection of tangent spaces. -/
namespace Brent.Paper2.Geometry.FullRankFamily
open Brent.Formal MvPowerSeries

variable {k σ τ : Type} [Field k] [Fintype σ] [Fintype τ]
  [DecidableEq σ] [DecidableEq τ]

theorem surjective_of_selected_minor
    (a : σ → MvPowerSeries τ k)
    (ha : ∀ i, constantCoeff (a i)=0)
    (sel : τ → σ)
    (hJ : IsUnit (linPart (fun i => a (sel i)))) :
    Function.Surjective (subst (R:=k) a) := by
  let b : τ → MvPowerSeries τ k := fun i => a (sel i)
  have hb : ∀ i, constantCoeff (b i)=0 := fun i => ha (sel i)
  have hb' : Function.Surjective (subst (R:=k) b) :=
    (subst_bijective hb hJ).2
  let ρ : τ → MvPowerSeries σ k := fun i => X (sel i)
  have hρ : HasSubst ρ := hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hsa := hasSubst_of_constantCoeff_zero ha
  intro g
  obtain ⟨f,hf⟩ := hb' g
  refine ⟨subst ρ f,?_⟩
  rw [subst_comp_subst_apply hρ hsa]
  have he : (fun i => subst a (ρ i))=b := by
    funext i
    exact subst_X hsa (sel i)
  rw [he,hf]

theorem dimension_from_formal_family {A : Type*} [CommRing A]
    (f : A →+* MvPowerSeries τ k) (hf : Function.Surjective f) :
    (Fintype.card τ : WithBot ℕ∞) ≤ ringKrullDim A := by
  have hm : StrictMono (PrimeSpectrum.comap f) :=
    Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
      (PrimeSpectrum.comap_injective_of_surjective f hf)
  let c := (varChain τ k).map (PrimeSpectrum.comap f) hm
  have hc := Order.LTSeries.length_le_krullDim c
  simpa only [c,LTSeries.map_length,varChain_length] using hc

end Brent.Paper2.Geometry.FullRankFamily
