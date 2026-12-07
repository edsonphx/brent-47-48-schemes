import Brent.Paper2.JetCertificate.LinearData
import Mathlib.Tactic.FinCases

/-! Lightweight independent check of the stored ten transverse rows and
their sparse mod-3 dual. It proves the literal pairing, not the higher
jet equations or independent upstream regeneration. -/
namespace Brent.Paper2.JetCertificate.PublicationSupport

def pairing (i j : Fin 10) : Int :=
  (dualRows i).foldl (fun acc t =>
    acc + t.2 * linearAt j t.1) 0

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem row_sizes : ∀ i : Fin 10, (linearRows i).size = 2304 := by
  intro i
  simp [linearRows]

theorem linear_dual_pairing (i j : Fin 10) :
    pairing i j % 3 = (if i = j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

end Brent.Paper2.JetCertificate.PublicationSupport

#print axioms Brent.Paper2.JetCertificate.PublicationSupport.row_sizes
#print axioms Brent.Paper2.JetCertificate.PublicationSupport.linear_dual_pairing
