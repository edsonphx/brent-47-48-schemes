import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.InverseChecked
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.Data

namespace Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
open Brent.PackedRank Brent.Paper2.RankWitness Brent.Paper2.Orbit Brent.Paper2.BinaryScheme
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def src3 := normalPoint (ZMod 3) dps8 16
def dst3 := normalPoint (ZMod 3) point 32

private theorem left_entries : ∀ (m : Fin 3) (i j : Vertex),
    (Gi m * G m) i j = (1 : FieldAction.Mat (ZMod 3)) i j := by decide +kernel
private theorem right_entries : ∀ (m : Fin 3) (i j : Vertex),
    (G m * Gi m) i j = (1 : FieldAction.Mat (ZMod 3)) i j := by decide +kernel
private theorem product_one : ∀ s, lambda s 0 * lambda s 1 * lambda s 2 = 1 := by decide +kernel

private def gaugeCheck (s : Term48) : Bool :=
  decide (∀ (m : Fin 3) (i j : Vertex),
    (lambda s m • (G m * FieldAction.cyc src3 s (m+0))) i j =
      (FieldAction.cyc dst3 (perm s) m * G (m+1)) i j)

private theorem gauges_0 : ∀ j : Fin 8,
    gaugeCheck (Fin.ofNat 48 (0+j.val)) = true := by decide +kernel

private theorem gauges_1 : ∀ j : Fin 8,
    gaugeCheck (Fin.ofNat 48 (8+j.val)) = true := by decide +kernel

private theorem gauges_2 : ∀ j : Fin 8,
    gaugeCheck (Fin.ofNat 48 (16+j.val)) = true := by decide +kernel

private theorem gauges_3 : ∀ j : Fin 8,
    gaugeCheck (Fin.ofNat 48 (24+j.val)) = true := by decide +kernel

private theorem gauges_4 : ∀ j : Fin 8,
    gaugeCheck (Fin.ofNat 48 (32+j.val)) = true := by decide +kernel

private theorem gauges_5 : ∀ j : Fin 8,
    gaugeCheck (Fin.ofNat 48 (40+j.val)) = true := by decide +kernel

theorem gauges : ∀ i : Fin 48, gaugeCheck i = true := by
  apply all_of_blocks8 _ 6 (by decide)
  intro b
  fin_cases b
  · exact gauges_0
  · exact gauges_1
  · exact gauges_2
  · exact gauges_3
  · exact gauges_4
  · exact gauges_5

theorem ternary_equivalence : FieldAction.GaugeEquivalent src3 dst3 := by
  apply FieldAction.equivalent_of_entries src3 dst3 0 G Gi
    (fun m => Matrix.ext (right_entries m)) (fun m => Matrix.ext (left_entries m))
    lambda perm (by rw [perm_binding]; exact Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.perm_injective) product_one
  intro s m
  apply Matrix.ext
  exact of_decide_eq_true (gauges s) m

theorem orbit_integral_mod3 :
    ((orbitRows point dir).map (Int.castRingHom (ZMod 3))).rank = 141 :=
  orbit_mod3_of_inverse point dir inverseColumn orbitInverse orbit_inverse_checked

theorem jac_rank_rat : FieldAction.jacRank (normalPoint Rat (ofTable Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.table) 32) = 2153 :=
  rational_catalogue_rank _ 32 0 Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.equivalent

theorem jac_rank_mod3 : FieldAction.jacRank (normalPoint (ZMod 3) (ofTable Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.table) 32) = 2153 := by
  have h := ternary_catalogue_rank point 32 ternary_equivalence
  rwa [point_binding] at h

theorem orbit_rank_rat : Module.finrank Rat (LinearMap.range (orbitDifferential
    (normalPoint Rat (ofTable Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.table) 32))) = 141 := by
  have h := orbitRank_of_rows point (32 : Rat) (by norm_num) dir
    (orbit_rows_rat point dir orbit_integral_mod3)
  rwa [point_binding] at h

theorem orbit_rank_mod3 : Module.finrank (ZMod 3) (LinearMap.range (orbitDifferential
    (normalPoint (ZMod 3) (ofTable Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.table) 32))) = 141 := by
  have h := orbitRank_of_rows point (32 : ZMod 3) (by decide) dir orbit_integral_mod3
  rwa [point_binding] at h

end Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan
