import Brent.Paper2.Nonlinear.EtaCorrectionValue
import Brent.Paper2.Nonlinear.EtaDivisionData
import Brent.Paper2.Nonlinear.EtaNumeratorPolynomials
import Mathlib.Tactic.FieldSimp

/-! Bind the original archived eta correction directly to its compact
physical numerator. Only the scalar denominators occurring in that
correction are required. This makes the binding available in the
exchanged chart before its independent graph-frame opens are checked. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Brent.Paper2.Nonlinear.Receiving.EtaArchivePolynomialBinding
open PhysicalSource GraphReflection DonorDivisionBoundary EtaDivisionData
open DonorDivisionPolynomial DonorDivisionActualCoefficients
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The three original encoded coefficients equal the physical
numerator formula on precisely its scalar denominator open. -/
theorem correction_matrix (b : GraphBase K)
    (ha : b.physical.A ≠ 0) (hz : b.physical.z + 1 ≠ 0)
    (hl : lvN b.physical ≠ 0) (he : etaDen b.physical ≠ 0) :
    !![EtaArchive.correction b 0, EtaArchive.correction b 1;
       EtaArchive.correction b 2, -EtaArchive.correction b 0] =
      eScale b.physical • etaNumer b.physical := by
  have hA : b.physical.A = b.A := rfl
  have hT : b.physical.T = b.T := rfl
  have hs : b.physical.s = b.s := rfl
  have hr : b.physical.r = b.r := rfl
  have hz' : b.physical.z = b.z := rfl
  have h7 := f7_binding b.physical
  have h9 := f9_binding b.physical
  rw [f7_factor] at h7
  rw [f9_factor] at h9
  have h10 := f10_binding b.physical
  have h16 := f16_binding b.physical
  have h17 := f17_binding b.physical
  have h18 := f18_binding b.physical
  have hd := etaDen_binding b.physical
  simp only [hA, hT, hs, hr, hz'] at h7 h9 h10 h16 h17 h18 hd ha hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EtaArchive.correction, EtaArchive.slot, EtaArchive.factors,
      h7, h9, h10, h16, h17, h18, hd, eScale, etaNumer, Fin.sum_univ_succ,
      hA, hT, hs, hr, hz', Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [ha, hz, hl, he] <;> ring

end Brent.Paper2.Nonlinear.Receiving.EtaArchivePolynomialBinding
