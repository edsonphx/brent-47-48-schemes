import Brent.Paper2.Nonlinear.SecondRootFirstLowerCrossSampleStageCertificates
import Brent.Paper2.Nonlinear.SecondRootSecondLowerCrossSampleStageCertificates
import Brent.Paper2.Nonlinear.SecondRootThirdLowerCrossSampleStageCertificates
import Brent.Paper2.Nonlinear.SecondRootFourthLowerCrossSampleStageCertificates
import Brent.Paper2.Nonlinear.SecondRootFifthLowerCrossSampleStageCertificates
import Brent.Paper2.Nonlinear.SecondRootSixthLowerCrossSampleStageCertificates
import Brent.Paper2.Nonlinear.SecondRootSeventhLowerCrossSampleStageCertificates

/-! Exact source bindings for all seven samples used by the original selected
cross minor. The selected interior rows use the K and P blocks. -/

namespace Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
open CrossRuling
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem sampleK_first : (sample 1 1 0).K = sampleK0 := by
  simp only [sample, leftRef_table, rightRef_table, ite_true]
  exact Matrix.ext (by decide +kernel)

theorem sampleK_second : (sample 1 1 1).K = sampleK1 := by
  simp only [sample, leftRef_table, rightRef_table, ite_true]
  exact Matrix.ext (by decide +kernel)

theorem sampleK_third : (sample 1 1 2).K = sampleK2 := by
  simp only [sample, leftRef_table, rightRef_table, ite_true]
  exact Matrix.ext (by decide +kernel)

theorem sampleK_fourth : (sample 1 1 3).K = sampleK3 := by
  simp only [sample, leftRef_table, rightRef_table, ite_true]
  exact Matrix.ext (by decide +kernel)

theorem sampleK_fifth : (sample 1 1 4).K = sampleK4 := by
  simp only [sample, leftRef_table, rightRef_table, ite_true]
  exact Matrix.ext (by decide +kernel)

theorem sampleK_sixth : (sample 1 1 5).K = sampleK5 := by
  simp only [sample, leftRef_table, rightRef_table, ite_true]
  exact Matrix.ext (by decide +kernel)

theorem sampleK_seventh : (sample 1 1 6).K = sampleK6 := by
  simp only [sample, leftRef_table, rightRef_table, ite_true]
  exact Matrix.ext (by decide +kernel)

def selectedSample : Fin 7 → Sample := ![
  ⟨sampleK0, sampleP0, 0, 390, 3, 597⟩,
  ⟨sampleK1, sampleP1, 0, 962, 3, 860⟩,
  ⟨sampleK2, sampleP2, 0, 911, 4, 90⟩,
  ⟨sampleK3, sampleP3, 0, 99, 4, 940⟩,
  ⟨sampleK4, sampleP4, 0, 479, 5, 194⟩,
  ⟨sampleK5, sampleP5, 0, 522, 5, 1015⟩,
  ⟨sampleK6, sampleP6, 0, 831, 21, 34⟩]


theorem sampleK_binding (k : Fin 7) :
    (sample 1 1 (Fin.ofNat 20 k.val)).K = (selectedSample k).K := by
  fin_cases k
  · exact sampleK_first
  · exact sampleK_second
  · exact sampleK_third
  · exact sampleK_fourth
  · exact sampleK_fifth
  · exact sampleK_sixth
  · exact sampleK_seventh

theorem sampleP_binding (k : Fin 7) :
    (sample 1 1 (Fin.ofNat 20 k.val)).P = (selectedSample k).P := by
  fin_cases k
  · exact FirstPoint.sampleP_eq
  · exact SecondPoint.sampleP_eq
  · exact ThirdPoint.sampleP_eq
  · exact FourthPoint.sampleP_eq
  · exact FifthPoint.sampleP_eq
  · exact SixthPoint.sampleP_eq
  · exact SeventhPoint.sampleP_eq

theorem sample_scalar_binding (k : Fin 7) :
    (sample 1 1 (Fin.ofNat 20 k.val)).q = (selectedSample k).q ∧
    (sample 1 1 (Fin.ofNat 20 k.val)).c = (selectedSample k).c ∧
    (sample 1 1 (Fin.ofNat 20 k.val)).d = (selectedSample k).d := by
  fin_cases k <;>
    simp only [sample, leftRef_table, rightRef_table, ite_true] <;>
    decide +kernel

theorem pointRow_eq_of_first_blocks (s t : Sample) (i : Fin 48) (j : Fin 160)
    (hi : i.val < 32) (hK : s.K = t.K) (hP : s.P = t.P)
    (hq : s.q = t.q) (hc : s.c = t.c) (hd : s.d = t.d) :
    pointRow s i j = pointRow t i j := by
  have hty : i.val / 16 = 0 ∨ i.val / 16 = 1 := by omega
  rcases hty with hty | hty <;>
    simp [pointRow, hty, hK, hP, hq, hc, hd]

theorem pointRow_binding (k : Fin 7) (i : Fin 48) (j : Fin 160) (hi : i.val < 32) :
    pointRow (sample 1 1 (Fin.ofNat 20 k.val)) i j = pointRow (selectedSample k) i j := by
  obtain ⟨hq, hc, hd⟩ := sample_scalar_binding k
  exact pointRow_eq_of_first_blocks _ _ i j hi (sampleK_binding k) (sampleP_binding k) hq hc hd

end Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
