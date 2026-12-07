import Brent.Paper2.Nonlinear.ActualWeightedSpectral
import Brent.Paper2.Nonlinear.RankCoefficient

/-! Combine the actual mixed-characteristic source ring supplied
by development contributor with the division-free weighted polynomial kernel.
The coefficient vector is allowed to live in the whole fraction
field; it need not have a specialization at either witness. -/
namespace Brent.Paper2.Nonlinear.ActualWeightedCrossKernel
open scoped BigOperators
open MvPolynomial
open CrossPolynomialOperator
open WeightedCrossRank (polyWeight weightedRow)
open RankSource
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq K

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Compatibility names for the canonical polynomial naturality
lemmas. Keep a single proof of each mapping identity. -/
theorem map_polyRow (f : R →+* S) (a : Data R) (g : Fin 2)
    (i : Fin 96) (k : Fin 160) :
    MvPolynomial.map f (polyRow a g i k)=polyRow (a.map f) g i k :=
  RankCoefficient.map_poly_row f a g i k

theorem map_polyCubic (f : R →+* S) (a : Data R) :
    MvPolynomial.map f (polyCubic a)=polyCubic (a.map f) :=
  RankCoefficient.map_poly_cubic f a

theorem map_polyWeight (f : R →+* S) (a : Data R) :
    MvPolynomial.map f (polyWeight a)=polyWeight (a.map f) :=
  RankCoefficient.map_poly_weight f a

theorem map_weightedRow (f : R →+* S) (a : Data R) (g : Fin 2)
    (i : Fin 96) (k : Fin 160) :
    MvPolynomial.map f (weightedRow a g i k)=weightedRow (a.map f) g i k :=
  RankCoefficient.map_weighted_row f a g i k

def actualData : Data K := physicalData base firstRoot secondRoot

/-- Exact rank descent for the actual generic source and BOTH
archived graph-root witness orders. There is no remaining
abstract coefficient-ring, embedding, or reference specialization
premise in this statement. The weighted row identities themselves
are the remaining geometric input. -/
theorem actual_kernel (o g : Fin 2) (v : Fin 160 → K)
    (hv : ∀ i, polyCubic actualData ∣
      ∑ k : Fin 160,v k • weightedRow actualData g i k) :
    v=0 :=
  RankCoefficient.physical_weighted_kernel o g v hv

end
end Brent.Paper2.Nonlinear.ActualWeightedCrossKernel
