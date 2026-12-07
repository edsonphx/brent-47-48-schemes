import Brent.Paper2.SymmetryClassification.Chart.Binding
import Brent.Paper2.SymmetryClassification.Trace.AgarwalReplacement

namespace Brent.Paper2.SymmetryClassification.Chart.ReplacementThreeHalf
open Brent.Paper2.Early.RationalFamilies Brent.Paper2.Early.Catalogue18
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def src : D := point Chart1.family ((-3 / 2) : Rat)
def dst : D := Rank.normalPoint Rat (Rank.packedPoint Brent.Paper2.SymmetryClassification.AgarwalReplacement.rawRows) 1024
def perm : Term48 → Term48 := ![0, 1, 2, 44, 3, 4, 5, 6, 36, 7, 8, 43, 9, 10, 11, 12, 45, 13, 42, 14, 15, 41, 16, 17, 37, 18, 19, 38, 20, 21, 22, 40, 23, 46, 39, 24, 25, 26, 27, 47, 28, 29, 30, 31, 32, 33, 34, 35]
def lambda : Term48 → Fin 3 → Rat := ![
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![-1, -8, (1 / 8)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![-1, 8, (-1 / 8)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![-1, 8, (-1 / 8)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 2, (1 / 8)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![-1, -8, (1 / 8)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)],
  ![4, 8, (1 / 32)]
]

theorem perm_injective : Function.Injective perm := by decide +kernel
theorem lambda_product : ∀ s, lambda s 0 * lambda s 1 * lambda s 2 = 1 := by
  decide +kernel

private def check (s : Term48) : Bool :=
  decide (∀ (m : Fin 3) (i j : Vertex),
    cyc dst (perm s) m i j = lambda s m * cyc src s m i j)

private theorem block0 : ∀ j : Fin 8,
    check (Fin.ofNat 48 (0+j.val)) = true := by
  decide +kernel

private theorem block1 : ∀ j : Fin 8,
    check (Fin.ofNat 48 (8+j.val)) = true := by
  decide +kernel

private theorem block2 : ∀ j : Fin 8,
    check (Fin.ofNat 48 (16+j.val)) = true := by
  decide +kernel

private theorem block3 : ∀ j : Fin 8,
    check (Fin.ofNat 48 (24+j.val)) = true := by
  decide +kernel

private theorem block4 : ∀ j : Fin 8,
    check (Fin.ofNat 48 (32+j.val)) = true := by
  decide +kernel

private theorem block5 : ∀ j : Fin 8,
    check (Fin.ofNat 48 (40+j.val)) = true := by
  decide +kernel

theorem all_checks : ∀ s : Term48, check s = true := by
  apply RankWitness.all_of_blocks8 _ 6 (by decide)
  intro b
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5

theorem factor_equalities : ∀ s m i j,
    cyc dst (perm s) m i j = lambda s m * cyc src s m i j :=
  fun s => of_decide_eq_true (all_checks s)

theorem explicit_equivalence : RawEquivalent (cyc src) (cyc dst) 0 1 :=
  scaling_equiv src dst lambda perm perm_injective lambda_product factor_equalities

theorem surface_binding : Surface1.surface (2 : Rat) ((-3 / 2)) = src :=
  surface_two_eq_chart ((-3 / 2) : Rat) (by decide +kernel)

theorem dst_binding : dst = normalized Brent.Paper2.SymmetryClassification.AgarwalReplacement.table 1024 :=
  packed_normalized Brent.Paper2.SymmetryClassification.AgarwalReplacement.rawRows 1024

theorem surface_equivalence :
    RawEquivalent (cyc (Surface1.surface (2 : Rat) ((-3 / 2))))
      (ratCyc (cycRaw Brent.Paper2.SymmetryClassification.AgarwalReplacement.table) 1024) 0 1 := by
  have h := explicit_equivalence
  rw [← surface_binding,dst_binding] at h
  simpa only [normalized,cyc_fromCyc] using h

end Brent.Paper2.SymmetryClassification.Chart.ReplacementThreeHalf
