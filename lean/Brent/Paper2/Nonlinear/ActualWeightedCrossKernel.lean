import Brent.Paper2.Nonlinear.ActualWeightedSpectral
import Brent.Paper2.Nonlinear.Agent27RankReference

/-! Combine the actual mixed-characteristic source ring supplied
by Agent 27 with the division-free weighted polynomial kernel.
The coefficient vector is allowed to live in the whole fraction
field; it need not have a specialization at either witness. -/
namespace Brent.Paper2.Nonlinear.ActualWeightedCrossKernel
open scoped BigOperators
open MvPolynomial
open CrossPolynomialOperator
open WeightedCrossRank (polyWeight weightedRow)
open Agent27RankSource
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_polyRow (f : R →+* S) (a : Data R) (g : Fin 2)
    (i : Fin 96) (k : Fin 160) :
    MvPolynomial.map f (polyRow a g i k)=polyRow (a.map f) g i k := by
  unfold polyRow
  rw [row_map,map_map_data,map_map_data]
  have e : (MvPolynomial.map f).comp
      (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)=
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [e]
  simp

theorem map_polyCubic (f : R →+* S) (a : Data R) :
    MvPolynomial.map f (polyCubic a)=polyCubic (a.map f) := by
  unfold polyCubic
  rw [cubic_map,map_map_data,map_map_data]
  have e : (MvPolynomial.map f).comp
      (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)=
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [e]
  simp

theorem map_polyWeight (f : R →+* S) (a : Data R) :
    MvPolynomial.map f (polyWeight a)=polyWeight (a.map f) := by
  simp [polyWeight,WeightedCrossProjector.commonWeight,q,Data.map,Ref.map]

theorem map_weightedRow (f : R →+* S) (a : Data R) (g : Fin 2)
    (i : Fin 96) (k : Fin 160) :
    MvPolynomial.map f (weightedRow a g i k)=weightedRow (a.map f) g i k := by
  rw [weightedRow,map_mul,map_polyWeight,map_polyRow]
  rfl

def actualData : Data K := physicalData base firstRoot secondRoot

/-- Exact rank descent for the actual generic source and BOTH
archived graph-root witness orders. There is no remaining
abstract coefficient-ring, embedding, or reference specialization
premise in this statement. The weighted row identities themselves
are the remaining geometric input. -/
theorem actual_kernel (o g : Fin 2) (v : Fin 160 → K)
    (hv : ∀ i, polyCubic actualData ∣
      ∑ k : Fin 160,v k • weightedRow actualData g i k) :
    v=0 := by
  obtain ⟨a,ha,hb⟩ := Agent27RankReference.lift_data o
  apply WeightedCrossRank.kernel (mark o) (emb o) (emb_inj o) a o g hb v
  intro i
  simp only [map_polyCubic,map_weightedRow,ha]
  exact hv i

end
end Brent.Paper2.Nonlinear.ActualWeightedCrossKernel
