import Brent.Paper2.Archive.Ambient.ProjectedBasis
import Brent.Paper2.Archive.Ambient.ProjectedSource
import Brent.Paper2.Archive.Ambient.ProjectedEval
import Brent.Paper2.Archive.SparseExponentTable
import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

/-! Small compositional certificates for the unchanged projected checker.

The basis and source modules bind shared literal polynomials to the original
ambient formulas and archive reader. A coordinate is certified in two closed
steps: materialize its residual from those bound basis entries, then check the
cleared identity on literal polynomials. The opaque binding theorems transport
the result back to `AmbientChart.projectedCheck`; neither the source archive
nor the 768 outer formulas are reconstructed by a coordinate check.

Candidate residual literals are untrusted data. Every one must satisfy the
exact sparse-list equality premise below, checked with `kernel_rfl` after
materializing its six exponent coordinates. The final Boolean equality is
also checked by the kernel, using the original checker's exact-list evaluator.
-/
namespace Brent.Paper2.Archive.AmbientChart.ProjectedCertificates
open SparseRat

set_option Elab.async false

/-- The shared basis has already been bound to the original ambient formulas. -/
def basisResidual (a b c : Fin 8) : S :=
  ProjectedEval.residualValues ProjectedBasis.denominatorValue
    ProjectedBasis.outerValue a b c

theorem basisResidual_eq (a b c : Fin 8) :
    basisResidual a b c =
      residual (pivots 0 a) (pivots 1 b) (pivots 2 c) :=
  ProjectedEval.residualValues_eq ProjectedBasis.denominatorValue
    ProjectedBasis.outerValue ProjectedBasis.denominator_binding.symm
    (fun q m i => (ProjectedBasis.outer_binding q m i).symm) a b c

/-- Only source-bound target values and a certified residual reach the check. -/
theorem check_eq_values (a b c : Fin 8) (res : S)
    (hres : basisResidual a b c = res) :
    projectedCheck a b c =
      ProjectedEval.checkValues
        (ProjectedSource.targetNumValue a b c)
        (ProjectedSource.targetDenValue a b c)
        ProjectedBasis.denominatorValue res := by
  rw [ProjectedSource.original_eq_values a b c,
    ProjectedBasis.denominator_binding, ← basisResidual_eq a b c, hres]
  exact (ProjectedEval.checkValues_eq _ _ _ _).symm

/-- A coordinate proof contains both exact data binding and the closed check. -/
theorem projected_of_values (a b c : Fin 8) (res : S)
    (hres : basisResidual a b c = res)
    (hcheck : ProjectedEval.checkValues
      (ProjectedSource.targetNumValue a b c)
      (ProjectedSource.targetDenValue a b c)
      ProjectedBasis.denominatorValue res = true) :
    projectedCheck a b c = true :=
  (check_eq_values a b c res hres).trans hcheck

/-- Structural finite coverage; this theorem never evaluates a polynomial. -/
theorem allFin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) :
    ∀ i : Fin 8, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

end Brent.Paper2.Archive.AmbientChart.ProjectedCertificates
