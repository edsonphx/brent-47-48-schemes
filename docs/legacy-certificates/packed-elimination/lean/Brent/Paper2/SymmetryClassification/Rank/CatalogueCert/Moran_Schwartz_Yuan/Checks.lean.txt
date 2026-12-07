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

private theorem steps_0 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (0+j.val)) = true := by decide +kernel

private theorem steps_1 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (8+j.val)) = true := by decide +kernel

private theorem steps_2 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (16+j.val)) = true := by decide +kernel

private theorem steps_3 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (24+j.val)) = true := by decide +kernel

private theorem steps_4 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (32+j.val)) = true := by decide +kernel

private theorem steps_5 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (40+j.val)) = true := by decide +kernel

private theorem steps_6 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (48+j.val)) = true := by decide +kernel

private theorem steps_7 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (56+j.val)) = true := by decide +kernel

private theorem steps_8 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (64+j.val)) = true := by decide +kernel

private theorem steps_9 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (72+j.val)) = true := by decide +kernel

private theorem steps_10 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (80+j.val)) = true := by decide +kernel

private theorem steps_11 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (88+j.val)) = true := by decide +kernel

private theorem steps_12 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (96+j.val)) = true := by decide +kernel

private theorem steps_13 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (104+j.val)) = true := by decide +kernel

private theorem steps_14 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (112+j.val)) = true := by decide +kernel

private theorem steps_15 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (120+j.val)) = true := by decide +kernel

private theorem steps_16 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (128+j.val)) = true := by decide +kernel

private theorem steps_17 : ∀ j : Fin 8,
    checkStep 3 (orbitOriginal point dir) trace (Fin.ofNat 141 (136+j.val)) = true := by decide +kernel

theorem steps : ∀ i : Fin 141, checkStep 3 (orbitOriginal point dir) trace i = true := by
  apply all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases b
  · exact steps_0
  · exact steps_1
  · exact steps_2
  · exact steps_3
  · exact steps_4
  · exact steps_5
  · exact steps_6
  · exact steps_7
  · exact steps_8
  · exact steps_9
  · exact steps_10
  · exact steps_11
  · exact steps_12
  · exact steps_13
  · exact steps_14
  · exact steps_15
  · exact steps_16
  · exact steps_17

private theorem pivot_checks_0 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (0+j.val)) = true := by decide +kernel

private theorem pivot_checks_1 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (8+j.val)) = true := by decide +kernel

private theorem pivot_checks_2 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (16+j.val)) = true := by decide +kernel

private theorem pivot_checks_3 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (24+j.val)) = true := by decide +kernel

private theorem pivot_checks_4 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (32+j.val)) = true := by decide +kernel

private theorem pivot_checks_5 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (40+j.val)) = true := by decide +kernel

private theorem pivot_checks_6 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (48+j.val)) = true := by decide +kernel

private theorem pivot_checks_7 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (56+j.val)) = true := by decide +kernel

private theorem pivot_checks_8 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (64+j.val)) = true := by decide +kernel

private theorem pivot_checks_9 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (72+j.val)) = true := by decide +kernel

private theorem pivot_checks_10 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (80+j.val)) = true := by decide +kernel

private theorem pivot_checks_11 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (88+j.val)) = true := by decide +kernel

private theorem pivot_checks_12 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (96+j.val)) = true := by decide +kernel

private theorem pivot_checks_13 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (104+j.val)) = true := by decide +kernel

private theorem pivot_checks_14 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (112+j.val)) = true := by decide +kernel

private theorem pivot_checks_15 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (120+j.val)) = true := by decide +kernel

private theorem pivot_checks_16 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (128+j.val)) = true := by decide +kernel

private theorem pivot_checks_17 : ∀ j : Fin 8,
    checkPivot 3 trace (Fin.ofNat 141 (136+j.val)) = true := by decide +kernel

theorem pivot_checks : ∀ i : Fin 141, checkPivot 3 trace i = true := by
  apply all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases b
  · exact pivot_checks_0
  · exact pivot_checks_1
  · exact pivot_checks_2
  · exact pivot_checks_3
  · exact pivot_checks_4
  · exact pivot_checks_5
  · exact pivot_checks_6
  · exact pivot_checks_7
  · exact pivot_checks_8
  · exact pivot_checks_9
  · exact pivot_checks_10
  · exact pivot_checks_11
  · exact pivot_checks_12
  · exact pivot_checks_13
  · exact pivot_checks_14
  · exact pivot_checks_15
  · exact pivot_checks_16
  · exact pivot_checks_17

private theorem cover_checks_0 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (0+j.val)) = true := by decide +kernel

private theorem cover_checks_1 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (8+j.val)) = true := by decide +kernel

private theorem cover_checks_2 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (16+j.val)) = true := by decide +kernel

private theorem cover_checks_3 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (24+j.val)) = true := by decide +kernel

private theorem cover_checks_4 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (32+j.val)) = true := by decide +kernel

private theorem cover_checks_5 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (40+j.val)) = true := by decide +kernel

private theorem cover_checks_6 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (48+j.val)) = true := by decide +kernel

private theorem cover_checks_7 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (56+j.val)) = true := by decide +kernel

private theorem cover_checks_8 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (64+j.val)) = true := by decide +kernel

private theorem cover_checks_9 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (72+j.val)) = true := by decide +kernel

private theorem cover_checks_10 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (80+j.val)) = true := by decide +kernel

private theorem cover_checks_11 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (88+j.val)) = true := by decide +kernel

private theorem cover_checks_12 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (96+j.val)) = true := by decide +kernel

private theorem cover_checks_13 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (104+j.val)) = true := by decide +kernel

private theorem cover_checks_14 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (112+j.val)) = true := by decide +kernel

private theorem cover_checks_15 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (120+j.val)) = true := by decide +kernel

private theorem cover_checks_16 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (128+j.val)) = true := by decide +kernel

private theorem cover_checks_17 : ∀ j : Fin 8,
    checkCover trace (Fin.ofNat 141 (136+j.val)) = true := by decide +kernel

theorem cover_checks : ∀ i : Fin 141, checkCover trace i = true := by
  apply all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases b
  · exact cover_checks_0
  · exact cover_checks_1
  · exact cover_checks_2
  · exact cover_checks_3
  · exact cover_checks_4
  · exact cover_checks_5
  · exact cover_checks_6
  · exact cover_checks_7
  · exact cover_checks_8
  · exact cover_checks_9
  · exact cover_checks_10
  · exact cover_checks_11
  · exact cover_checks_12
  · exact cover_checks_13
  · exact cover_checks_14
  · exact cover_checks_15
  · exact cover_checks_16
  · exact cover_checks_17

private theorem order_checks_0 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (0+j.val)) = true := by decide +kernel

private theorem order_checks_1 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (8+j.val)) = true := by decide +kernel

private theorem order_checks_2 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (16+j.val)) = true := by decide +kernel

private theorem order_checks_3 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (24+j.val)) = true := by decide +kernel

private theorem order_checks_4 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (32+j.val)) = true := by decide +kernel

private theorem order_checks_5 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (40+j.val)) = true := by decide +kernel

private theorem order_checks_6 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (48+j.val)) = true := by decide +kernel

private theorem order_checks_7 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (56+j.val)) = true := by decide +kernel

private theorem order_checks_8 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (64+j.val)) = true := by decide +kernel

private theorem order_checks_9 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (72+j.val)) = true := by decide +kernel

private theorem order_checks_10 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (80+j.val)) = true := by decide +kernel

private theorem order_checks_11 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (88+j.val)) = true := by decide +kernel

private theorem order_checks_12 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (96+j.val)) = true := by decide +kernel

private theorem order_checks_13 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (104+j.val)) = true := by decide +kernel

private theorem order_checks_14 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (112+j.val)) = true := by decide +kernel

private theorem order_checks_15 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (120+j.val)) = true := by decide +kernel

private theorem order_checks_16 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (128+j.val)) = true := by decide +kernel

private theorem order_checks_17 : ∀ j : Fin 8,
    checkOrder trace (Fin.ofNat 140 (136+j.val)) = true := by decide +kernel

theorem order_checks : ∀ i : Fin 140, checkOrder trace i = true := by
  apply all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases b
  · exact order_checks_0
  · exact order_checks_1
  · exact order_checks_2
  · exact order_checks_3
  · exact order_checks_4
  · exact order_checks_5
  · exact order_checks_6
  · exact order_checks_7
  · exact order_checks_8
  · exact order_checks_9
  · exact order_checks_10
  · exact order_checks_11
  · exact order_checks_12
  · exact order_checks_13
  · exact order_checks_14
  · exact order_checks_15
  · exact order_checks_16
  · exact order_checks_17

theorem orbit_integral_mod3 :
    ((orbitRows point dir).map (Int.castRingHom (ZMod 3))).rank = 141 :=
  orbit_mod3_of_trace point dir trace steps pivot_checks cover_checks order_checks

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
