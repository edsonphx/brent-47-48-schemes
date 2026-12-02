import Brent.Paper2.Nonlinear.CrossRankReferenceCertificates

/-! Exact computational checkpoints for the same two reference structures in
both orders. No coefficient, root, selected row, or inverse is changed. -/
namespace Brent.Paper2.Nonlinear.CrossRuling

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem mu_zero_value : mu 0 = 849 := by decide +kernel
theorem mu_one_value : mu 1 = 837 := by decide +kernel

theorem leftRef_table (o : Fin 2) :
    leftRef o = if o = 0 then reference837 else reference849 := by
  fin_cases o
  · simpa [leftRef, ell] using reference837_eq
  · simpa [leftRef, ell] using reference849_eq

theorem rightRef_table (o : Fin 2) :
    rightRef o = if o = 0 then reference849 else reference837 := by
  fin_cases o
  · simpa [rightRef, mu_zero_value] using reference849_eq
  · simpa [rightRef, mu_one_value] using reference837_eq

end Brent.Paper2.Nonlinear.CrossRuling
