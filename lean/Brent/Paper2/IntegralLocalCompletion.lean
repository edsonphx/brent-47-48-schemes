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

local instance fact_three_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

local instance zmodPrimePowerNontrivial (p n : Nat) [Fact p.Prime] :
    Nontrivial (ZMod (p^(n+1))) := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpow : 1 < p^(n+1) := by positivity
  letI : NeZero (p^(n+1)) := ⟨by omega⟩
  infer_instance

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

/-- The transition between centered finite quotients after a
coefficient map. This transports the actual equation ideal, not only
the ambient coefficient ring. -/
def centeredTransition
    (u : B →+* D) (qB : Decomposition B Vertex Term48)
    (qD : Decomposition D Vertex Term48)
    {m n : Nat} (h : m ≤ n)
    (hL : (idealAt qB).map (MvPowerSeries.map u) ≤ idealAt qD) :
    (AhatAt qB ⧸ (mX (Variable Vertex Term48) B^n).map
        (Ideal.Quotient.mk (idealAt qB))) →+*
      (AhatAt qD ⧸ (mX (Variable Vertex Term48) D^m).map
        (Ideal.Quotient.mk (idealAt qD))) :=
  (Ideal.quotQuotEquivQuotSup (idealAt qD)
      (mX (Variable Vertex Term48) D^m)).symm.toRingHom.comp
    ((relationTransition u (idealAt qB) (idealAt qD) h hL).comp
      (Ideal.quotQuotEquivQuotSup (idealAt qB)
        (mX (Variable Vertex Term48) B^n)).toRingHom)

def rectangleTransition
    (q : Decomposition A Vertex Term48) (c : A)
    {m n : Nat} (h : m ≤ n) :
    (AhatAt q ⧸ (rectangle (σ:=Variable Vertex Term48) c n).map
        (Ideal.Quotient.mk (idealAt q))) →+*
      (AhatAt q ⧸ (rectangle (σ:=Variable Vertex Term48) c m).map
        (Ideal.Quotient.mk (idealAt q))) :=
  Ideal.Quotient.factor (Ideal.map_mono
    (rectangle_le (σ:=Variable Vertex Term48) c h))

theorem centeredFiniteComparison_compatible
    (f : A →+* B) (g : A →+* D) (u : B →+* D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hu : u.comp f = g)
    (q : Decomposition A Vertex Term48)
    (c : A) {m n : Nat} (h : m ≤ n)
    (hc_n : RingHom.ker f = Ideal.span {c^n})
    (hc_m : RingHom.ker g = Ideal.span {c^m}) :
    (centeredTransition u (q.map f) (q.map g) h (by
        rw [idealAt_map]
        have hq : (q.map f).map u = q.map g := by
          apply Decomposition.eq_of_components <;>
            funext s a <;> simp [Decomposition.map, Function.comp_def, hu]
        rw [hq])) .comp
        (centeredFiniteComparison f hf q c n hc_n).toRingHom =
      (centeredFiniteComparison g hg q c m hc_m).toRingHom.comp
        (rectangleTransition q c h) := by
  apply RingHom.ext
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [centeredTransition, rectangleTransition,
    centeredFiniteComparison, finiteEquivRelations_mk,
    relationTransition_mk, reduceRelations, hu]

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

/-- The actual prime-three centered quotient comparisons commute
with every reduction ZMod(3^(n+1)) → ZMod(3^(m+1)). This is the
finite inverse-system compatibility needed before taking the mixed
maximal-adic completion. -/
theorem actual_three_centered_finite_compatible
    {m n : Nat} (h : m ≤ n) :
    (centeredTransition
      (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
        (ZMod (3^(m+1))))
      (Integral.dpsR0.map
        (PrimePowerCoefficientComparison.localReduction 3 (n+1)))
      (Integral.dpsR0.map
        (PrimePowerCoefficientComparison.localReduction 3 (m+1)))
      (Nat.add_le_add_right h 1) (by
        rw [idealAt_map]
        have hq :
            (Integral.dpsR0.map
              (PrimePowerCoefficientComparison.localReduction 3 (n+1))).map
                (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
                  (ZMod (3^(m+1)))) =
              Integral.dpsR0.map
                (PrimePowerCoefficientComparison.localReduction 3 (m+1)) := by
          apply Decomposition.eq_of_components <;>
            funext s a <;>
            simp [Decomposition.map, Function.comp_def,
              PrimePowerCoefficientComparison.localReduction_compatible,
              Nat.add_le_add_right]
        rw [hq]) .comp
      (centeredFiniteComparison
        (PrimePowerCoefficientComparison.localReduction 3 (n+1))
        (PrimePowerCoefficientComparison.localReduction_surjective 3 (n+1))
        Integral.dpsR0 (3 : Integral.R0) (n+1)
        (MixedAdicCoefficientComparison.local_kernel_span 3 (n+1))).toRingHom =
    (centeredFiniteComparison
      (PrimePowerCoefficientComparison.localReduction 3 (m+1))
      (PrimePowerCoefficientComparison.localReduction_surjective 3 (m+1))
      Integral.dpsR0 (3 : Integral.R0) (m+1)
      (MixedAdicCoefficientComparison.local_kernel_span 3 (m+1))).toRingHom.comp
      (rectangleTransition Integral.dpsR0 (3 : Integral.R0)
        (Nat.add_le_add_right h 1)) := by
  have hu :
      (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
        (ZMod (3^(m+1)))).comp
        (PrimePowerCoefficientComparison.localReduction 3 (n+1)) =
      PrimePowerCoefficientComparison.localReduction 3 (m+1) := by
    exact PrimePowerCoefficientComparison.localReduction_compatible 3
      (Nat.add_le_add_right h 1)
  exact centeredFiniteComparison_compatible
    (PrimePowerCoefficientComparison.localReduction 3 (n+1))
    (PrimePowerCoefficientComparison.localReduction 3 (m+1))
    (ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1))
      (ZMod (3^(m+1))))
    (PrimePowerCoefficientComparison.localReduction_surjective 3 (n+1))
    (PrimePowerCoefficientComparison.localReduction_surjective 3 (m+1))
    hu Integral.dpsR0 (3 : Integral.R0) (Nat.add_le_add_right h 1)
    (MixedAdicCoefficientComparison.local_kernel_span 3 (n+1))
    (MixedAdicCoefficientComparison.local_kernel_span 3 (m+1))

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
