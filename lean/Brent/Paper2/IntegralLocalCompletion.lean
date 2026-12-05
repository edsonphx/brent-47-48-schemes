import Brent.Paper2.IntegralConsequences
import Brent.Formal.MixedAdicCoefficientComparison
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact finite mixed-adic comparison for the actual centered Brent
equations. The relation ideal is transported through the coefficient map;
it is never discarded or replaced by its tangent ideal. -/
namespace Brent.Paper2.IntegralLocalCompletion

open Brent.Paper2.Formal
open Brent.Formal
open Brent.Formal.MixedAdicCompleteness
open Brent.Formal.MixedAdicCoefficientComparison
open MvPowerSeries

noncomputable section

variable {A B : Type} [CommRing A] [Nontrivial A]
  [CommRing B] [Nontrivial B]
variable (f : A →+* B)
variable (q : Decomposition A Vertex Term48)

theorem idealAt_map :
    (idealAt q).map (MvPowerSeries.map f) = idealAt (q.map f) := by
  rw [idealAt, idealAt, Ideal.map_span, ← Set.range_comp]
  congr 1
  funext e
  exact IntegralConsequences.eqAt_map f q e

/-- The exact finite quotient comparison for the centered Brent chart.
At order n the source remembers both the coefficient ideal (c^n) and
the variable ideal (X)^n; the target retains the actual reduced Brent
equations and the variable truncation. -/
def centeredFiniteComparison
    (hf : Function.Surjective f) (hq : q.Solves)
    (c : A) (n : Nat)
    (hc : RingHom.ker f = Ideal.span {c^n}) :
    (AhatAt q ⧸ (rectangle (σ:=Variable Vertex Term48) c n).map
        (Ideal.Quotient.mk (idealAt q))) ≃+*
      (AhatAt (q.map f) ⧸
        (mX (Variable Vertex Term48) B^n).map
          (Ideal.Quotient.mk (idealAt (q.map f)))) := by
  have hL :
      (idealAt q).map (MvPowerSeries.map f) ⊔
          mX (Variable Vertex Term48) B^n =
        idealAt (q.map f) ⊔ mX (Variable Vertex Term48) B^n := by
    rw [idealAt_map]
  exact
    (Ideal.quotQuotEquivQuotSup (idealAt q)
      (rectangle (σ:=Variable Vertex Term48) c n)).trans
      ((finiteEquivRelations f hf (idealAt q) c n hc).trans
        ((Ideal.quotEquivOfEq hL).trans
          (Ideal.quotQuotEquivQuotSup
            (idealAt (q.map f)) (mX (Variable Vertex Term48) B^n)).symm))

@[simp] theorem centeredFiniteComparison_mk
    (hf : Function.Surjective f) (hq : q.Solves)
    (c : A) (n : Nat)
    (hc : RingHom.ker f = Ideal.span {c^n})
    (s : MvPowerSeries (Variable Vertex Term48) A) :
    centeredFiniteComparison f hf q hq c n hc
      (Ideal.Quotient.mk _
        (Ideal.Quotient.mk (idealAt q) s)) =
      Ideal.Quotient.mk _
        (Ideal.Quotient.mk (idealAt (q.map f)) (MvPowerSeries.map f s)) := by
  simp [centeredFiniteComparison, finiteEquivRelations_mk,
    reduceRelations, idealAt_map]

end
end Brent.Paper2.IntegralLocalCompletion
