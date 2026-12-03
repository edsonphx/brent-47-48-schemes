import Brent.Formal.PowerSeriesDimension
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# An order-seven equation is invisible modulo `m^7` (paper.tex, line 262)

"Imposing `z_1^7 = 0` in a power series ring leaves its sixth-order quotient
unchanged and lowers its Krull dimension by one."

Here `A = k⟦z_0, …, z_n⟧` and `z = z_0`.
* `span_le_pow`, `sixth_order_unchanged`: `(z^7) ⊆ m^7`, so
  `(A/(z^7)) / m^7 ≅ A / m^7`.
* `krullDim_drop`: `dim A/(z^7) + 1 = dim A`; with `dim A = n + 1`
  (`krullDim_ambient`) this is `krullDim_quotient_succ`.
-/
namespace Brent.Paper2.Early.Truncation
open MvPowerSeries IsLocalRing

variable (k : Type) [Field k] (n : ℕ)

abbrev A := MvPowerSeries (Fin (n + 1)) k

/-- The first variable `z_1` of the paper (index `0` here). -/
noncomputable abbrev z : A k n := X 0

theorem z_mem : z k n ∈ maximalIdeal (A k n) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
  simp

theorem z_pow_ne_zero : z k n ^ 7 ≠ 0 := by
  intro h
  have := congrArg (coeff (R := k) (Finsupp.single (0 : Fin (n + 1)) 7)) h
  rw [X_pow_eq, coeff_monomial_same, map_zero] at this
  exact one_ne_zero this

theorem span_le_pow :
    Ideal.span {z k n ^ 7} ≤ maximalIdeal (A k n) ^ 7 :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.pow_mem_pow (z_mem k n) 7))

/-- The sixth-order quotient is unchanged by imposing `z^7 = 0`. -/
noncomputable def sixth_order_unchanged :
    (A k n ⧸ Ideal.span {z k n ^ 7}) ⧸
        (maximalIdeal (A k n) ^ 7).map (Ideal.Quotient.mk (Ideal.span {z k n ^ 7})) ≃+*
      A k n ⧸ maximalIdeal (A k n) ^ 7 :=
  (DoubleQuot.quotQuotEquivQuotSup _ _).trans
    (Ideal.quotEquivOfEq (sup_eq_right.mpr (span_le_pow k n)))

/-- Imposing `z^7 = 0` lowers the Krull dimension by one. -/
theorem krullDim_drop :
    ringKrullDim (A k n ⧸ Ideal.span {z k n ^ 7}) + 1 = ringKrullDim (A k n) :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (z_pow_ne_zero k n))
    (Ideal.pow_mem_of_mem _ (z_mem k n) 7 (by norm_num))

theorem krullDim_ambient : ringKrullDim (A k n) = (n + 1 : ℕ) := by
  rw [Brent.Formal.ringKrullDim_mvPowerSeries, Fintype.card_fin]

/-- With `dim A = n + 1`, the quotient has dimension `n`, stated additively. -/
theorem krullDim_quotient_succ :
    ringKrullDim (A k n ⧸ Ideal.span {z k n ^ 7}) + 1 = ((n + 1 : ℕ) : WithBot ℕ∞) :=
  (krullDim_drop k n).trans (krullDim_ambient k n)

end Brent.Paper2.Early.Truncation
