import Brent.Paper2.BinaryScheme.OrbitParameterRigidity
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.Hom.InjSurj

/-! All-order detection at the actual marked local ring over every
extension field. Unlike regularity alone, this gives an actual domain
and a useful comparison lemma for a selected independent equation system.
No coefficient field in the source of the comparison is required. -/
namespace Brent.Paper2.BinaryOrbit
open IsLocalRing Brent.Formal
open Brent.Paper2.BinaryScheme Brent.Paper2.Orbit Brent.Paper2.GermFamily
open scoped BigOperators

noncomputable section

theorem surjection_injective_of_full_jet
    {A B k σ : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Field k] [Fintype σ] [DecidableEq σ]
    (r : A →+* B) (hr : Function.Surjective r)
    (g : B →+* MvPowerSeries σ k)
    (hres : ∀ b : B, MvPowerSeries.constantCoeff (g b) = 0 ↔ b ∈ maximalIdeal B)
    (z : σ → B) (hz : IdLinear (fun i => g (z i)))
    (hdim : Module.finrank (ResidueField A) (CotangentSpace A) ≤ Fintype.card σ) :
    Function.Injective r := by
  letI : IsLocalHom r := IsLocalHom.of_surjective r hr
  let f := g.comp r
  have hres' (a : A) : MvPowerSeries.constantCoeff (f a) = 0 ↔ a ∈ maximalIdeal A := by
    change MvPowerSeries.constantCoeff (g (r a)) = 0 ↔ _
    rw [hres]
    change a ∈ (maximalIdeal B).comap r ↔ _
    rw [maximalIdeal_comap]
  choose y hy using fun i => hr (z i)
  have hjet : IdLinear (fun i => f (y i)) := by
    have he : (fun i => f (y i)) = (fun i => g (z i)) := by
      funext i
      change g (r (y i)) = g (z i)
      rw [hy i]
    rwa [he]
  have hinj := Brent.BinaryScheme.ParameterRigidity.injective_of_full_jet f hres' y hjet hdim
  intro a b hab
  apply hinj
  change g (r a) = g (r b)
  rw [hab]

abbrev BinaryLocalOver {K : Type} [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint) :=
  PointLocalRing (binaryOver f p) (binaryOver_solves f p)

/-- Construct an actual normalized orbit-germ parameter map at any
base-changed binary point. This is not a formal family imposed on an
unrelated coordinate model. -/
theorem binary_full_jet {K : Type} [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint) :
    ∃ g : BinaryLocalOver f p →+* MvPowerSeries (Fin 139) K,
      (∀ a : BinaryLocalOver f p,
        MvPowerSeries.constantCoeff (g a) = 0 ↔ a ∈ maximalIdeal (BinaryLocalOver f p)) ∧
      ∃ y : Fin 139 → BinaryLocalOver f p, IdLinear (fun i => g (y i)) := by
  classical
  let b := binaryOver f p
  obtain ⟨dir,hdir⟩ := Census.Minors.exists_independent_subfamily
    (coefficient b) (n := 139) (by rw [show b = binaryOver f p from rfl,binaryOver_orbit_rank])
  let d := family b dir
  have hb : b.Solves := binaryOver_solves f p
  have hd : d.Solves := family_solves b dir hb
  have hbase : ∀ x, residue K 139 (d.coordinates x) = b.coordinates x :=
    family_base b dir
  let g := pull b hb d hd hbase
  let F := (germSeries K 139).comp g
  letI : IsLocalHom g := inferInstance
  have hres (a : BinaryLocalOver f p) :
      MvPowerSeries.constantCoeff (F a) = 0 ↔ a ∈ maximalIdeal (BinaryLocalOver f p) := by
    change MvPowerSeries.constantCoeff (germSeries K 139 (g a)) = 0 ↔ _
    rw [germSeries_residue_apply,germ_residue_zero_iff]
    change a ∈ (maximalIdeal (Germ K 139)).comap g ↔ _
    rw [maximalIdeal_comap]
  have hli : LinearIndependent K (derivative d).row := by
    have he : (derivative d).row = coefficient b ∘ dir := by
      funext i x
      exact family_jet b dir i x
    rwa [he]
  obtain ⟨y,hy⟩ := exists_normalized_lifts b hb d hd hbase hli
  refine ⟨F,hres,y,?_⟩
  intro i
  have h := germSeries_maps_square K 139 (hy i)
  change LowZero 2 (germSeries K 139 (g (y i)-param K 139 i)) at h
  rw [map_sub,germSeries_param] at h
  exact h

theorem binary_cotangent_bound {K : Type} [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint) :
    Module.finrank (ResidueField (BinaryLocalOver f p))
      (CotangentSpace (BinaryLocalOver f p)) ≤ Fintype.card (Fin 139) := by
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,Fintype.card_fin]
  have h := pointMaximalIdeal_spanFinrank_le (binaryOver f p) (binaryOver_solves f p)
  rw [variable_count_47,binaryOver_jacobian_rank f p] at h
  exact ENat.coe_le_coe.mp (by simpa using h)

theorem binary_orbit_series_injective {K : Type} [Field K]
    (f : ZMod 2 →+* K) (p : BinaryPoint) :
    ∃ g : BinaryLocalOver f p →+* MvPowerSeries (Fin 139) K, Function.Injective g := by
  obtain ⟨g,hres,y,hy⟩ := binary_full_jet f p
  exact ⟨g,Brent.BinaryScheme.ParameterRigidity.injective_of_full_jet g hres y hy
    (binary_cotangent_bound f p)⟩

theorem binary_local_domain {K : Type} [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint) :
    IsDomain (BinaryLocalOver f p) := by
  obtain ⟨g,hg⟩ := binary_orbit_series_injective f p
  exact Function.Injective.isDomain g hg

/-- Any actual local equation subsystem surjecting to the Brent local
ring with cotangent dimension at most 139 is already the same local ring.
In particular, this is the all-order comparison needed for a selected
Jacobian minor; the upper bound must be proved for that subsystem. -/
theorem binary_subsystem_injective {A K : Type} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [Field K] (f : ZMod 2 →+* K) (p : BinaryPoint)
    (r : A →+* BinaryLocalOver f p) (hr : Function.Surjective r)
    (hdim : Module.finrank (ResidueField A) (CotangentSpace A) ≤ 139) :
    Function.Injective r := by
  obtain ⟨g,hres,y,hy⟩ := binary_full_jet f p
  exact surjection_injective_of_full_jet r hr g hres y hy (by simpa using hdim)

end
end Brent.Paper2.BinaryOrbit
