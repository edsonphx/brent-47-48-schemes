import Brent.Paper2.SymmetryClassification.Chart.Binding
import Brent.Paper2.SymmetryClassification.Trace.LwhOne

namespace Brent.Paper2.SymmetryClassification.Chart.LwhOne
open Brent.Paper2.Early.RationalFamilies Brent.Paper2.Early.Catalogue18
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def src : D := point Lwh.family (1 : Rat)
def dst : D := Rank.normalPoint Rat (Rank.packedPoint Brent.Paper2.SymmetryClassification.LwhOne.rawRows) 512
def perm : Term48 → Term48 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]
def lambda : Term48 → Fin 3 → Rat := ![
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)],
  ![8, 8, (1 / 64)]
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

theorem surface_binding : Surface1.surface (1 : Rat) 0 = src :=
  Surface1.surface_zero (1 : Rat) (by norm_num)

theorem dst_binding : dst = normalized Brent.Paper2.SymmetryClassification.LwhOne.table 512 :=
  packed_normalized Brent.Paper2.SymmetryClassification.LwhOne.rawRows 512

theorem surface_equivalence :
    RawEquivalent (cyc (Surface1.surface (1 : Rat) 0))
      (ratCyc (cycRaw Brent.Paper2.SymmetryClassification.LwhOne.table) 512) 0 1 := by
  have h := explicit_equivalence
  rw [← surface_binding,dst_binding] at h
  simpa only [normalized,cyc_fromCyc] using h

end Brent.Paper2.SymmetryClassification.Chart.LwhOne
