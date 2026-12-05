import Brent.Paper2.IntegralConsequences
import Brent.Formal.MixedAdicCoefficientComparison
import Brent.Formal.PrimePowerCoefficientComparison
import Brent.Paper2.IntegralPrimeModels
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
    (hf : Function.Surjective f)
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
    (hf : Function.Surjective f)
    (c : A) (n : Nat)
    (hc : RingHom.ker f = Ideal.span {c^n})
    (s : MvPowerSeries (Variable Vertex Term48) A) :
    centeredFiniteComparison f hf q c n hc
      (Ideal.Quotient.mk _
        (Ideal.Quotient.mk (idealAt q) s)) =
      Ideal.Quotient.mk _
        (Ideal.Quotient.mk (idealAt (q.map f)) (MvPowerSeries.map f s)) := by
  simp [centeredFiniteComparison, finiteEquivRelations_mk,
    reduceRelations, idealAt_map]

/-- Every prime-power reduction of the actual local-integer
DPS48 chart has the exact centered finite quotient comparison. The
truncation order is shifted by one so the coefficient quotient is
nontrivial even at the first level. -/
theorem oddPrime_centered_finite (p : Nat) [Fact p.Prime]
    (hodd : p ≠ 2) (n : Nat) :
    (AhatAt (IntegralPrimeModels.localPoint p hodd) ⧸
        (rectangle (σ:=Variable Vertex Term48) (p : IntegralPrimeModels.LocalIntegers p)
          (n+1)).map
          (Ideal.Quotient.mk
            (idealAt (IntegralPrimeModels.localPoint p hodd)))) ≃+*
      (AhatAt ((IntegralPrimeModels.localPoint p hodd).map
          (PrimePowerCoefficientComparison.localReduction p (n+1))) ⧸
        (mX (Variable Vertex Term48) (ZMod (p^(n+1)))^(n+1)).map
          (Ideal.Quotient.mk
            (idealAt ((IntegralPrimeModels.localPoint p hodd).map
              (PrimePowerCoefficientComparison.localReduction p (n+1))))) := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  letI : NeZero (p^(n+1)) := ⟨by
    have hpow : 1 < p^(n+1) := by positivity
    omega⟩
  exact centeredFiniteComparison
    (PrimePowerCoefficientComparison.localReduction p (n+1))
    (PrimePowerCoefficientComparison.localReduction_surjective p (n+1))
    (IntegralPrimeModels.localPoint p hodd)
    (p : IntegralPrimeModels.LocalIntegers p) (n+1)
    (MixedAdicCoefficientComparison.local_kernel_span p (n+1))

theorem localPoint_three_eq :
    IntegralPrimeModels.localPoint 3 (by decide) = Integral.dpsR0 := by
  unfold IntegralPrimeModels.localPoint Integral.dpsR0
  have hu : (IntegralPrimeModels.sixteen_unit 3 (by decide)).unit =
      Integral.unit16.unit := by
    apply Units.ext
    rfl
  rw [hu]

/-- The concrete prime-three instance, with the original marked
integral DPS48 solution and no auxiliary unit-minor assumption. -/
theorem actual_three_centered_finite (n : Nat) :
    (AhatAt Integral.dpsR0 ⧸
        (rectangle (σ:=Variable Vertex Term48) (3 : Integral.R0) (n+1)).map
          (Ideal.Quotient.mk (idealAt Integral.dpsR0))) ≃+*
      (AhatAt (Integral.dpsR0.map
          (PrimePowerCoefficientComparison.localReduction 3 (n+1))) ⧸
        (mX (Variable Vertex Term48) (ZMod (3^(n+1)))^(n+1)).map
          (Ideal.Quotient.mk
            (idealAt (Integral.dpsR0.map
              (PrimePowerCoefficientComparison.localReduction 3 (n+1))))) := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [← localPoint_three_eq]
  exact oddPrime_centered_finite 3 (by decide) n

end
end Brent.Paper2.IntegralLocalCompletion
