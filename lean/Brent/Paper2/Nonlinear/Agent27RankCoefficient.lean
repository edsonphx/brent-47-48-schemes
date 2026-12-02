import Brent.Paper2.Nonlinear.Agent27RankReference
import Brent.Paper2.Nonlinear.WeightedCrossRank

/-! The coefficient operator is the operator of the actual ordered
physical chart, not an independently stipulated lifting of a minor.
The modular certificate detects injectivity of polynomial congruences
(including all quotient-coefficient columns). It never asserts
vanishing of a characteristic-zero polynomial from modular samples. -/
namespace Brent.Paper2.Nonlinear.Agent27RankCoefficient
open scoped BigOperators
open MvPolynomial CrossPolynomialOperator
open Agent27RankSource Agent27RankReference
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K

section Naturality
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_poly_row (f : R →+* S) (a : Data R) (g : Fin 2)
    (i : Fin 96) (k : Fin 160) :
    MvPolynomial.map f (polyRow a g i k)=polyRow (a.map f) g i k := by
  have hf : (MvPolynomial.map (σ:=Fin 2) f).comp MvPolynomial.C =
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [polyRow,row_map,map_map_data,hf,←map_map_data]
  simp [polyRow]

theorem map_poly_cubic (f : R →+* S) (a : Data R) :
    MvPolynomial.map f (polyCubic a)=polyCubic (a.map f) := by
  have hf : (MvPolynomial.map (σ:=Fin 2) f).comp MvPolynomial.C =
      (MvPolynomial.C : S →+* MvPolynomial (Fin 2) S).comp f := by
    ext x
    simp
  rw [polyCubic,cubic_map,map_map_data,hf,←map_map_data]
  simp [polyCubic]

theorem map_poly_weight (f : R →+* S) (a : Data R) :
    MvPolynomial.map f (WeightedCrossRank.polyWeight a)=
      WeightedCrossRank.polyWeight (a.map f) := by
  simp [WeightedCrossRank.polyWeight,WeightedCrossProjector.commonWeight,
    q,Data.map,Ref.map]

theorem map_weighted_row (f : R →+* S) (a : Data R) (g : Fin 2)
    (i : Fin 96) (k : Fin 160) :
    MvPolynomial.map f (WeightedCrossRank.weightedRow a g i k)=
      WeightedCrossRank.weightedRow (a.map f) g i k := by
  simp only [WeightedCrossRank.weightedRow,map_mul,map_poly_weight,map_poly_row]

end Naturality

def physical : Data K := physicalData base firstRoot secondRoot

/-- No unspecified coefficient ring, embedding, residue map, or
matching of the physical source with the archived witness remains.
This is the kernel of the full 96-row polynomial operator, with
both constant boundary row groups included. The theorem does NOT
claim that these boundary identities hold for generic moving roots. -/
theorem physical_kernel (o g : Fin 2) (v : Fin 160 → K)
    (hv : ∀ i, polyCubic physical ∣
      ∑ k : Fin 160,v k • polyRow physical g i k) : v=0 := by
  obtain ⟨a,he,hm⟩ := lift_data o
  have he' : a.map (emb o)=physical := he
  apply CrossPolynomialOperator.kernel (mark o) (emb o) (emb_inj o) a o g hm v
  intro i
  simp only [map_poly_cubic,map_poly_row,he']
  exact hv i

/-- The weighted version needed when affine scalars cannot be
cancelled inside a possibly nonreduced cubic quotient. -/
theorem physical_weighted_kernel (o g : Fin 2) (v : Fin 160 → K)
    (hv : ∀ i, polyCubic physical ∣
      ∑ k : Fin 160,v k • WeightedCrossRank.weightedRow physical g i k) :
    v=0 := by
  obtain ⟨a,he,hm⟩ := lift_data o
  have he' : a.map (emb o)=physical := he
  apply WeightedCrossRank.kernel (mark o) (emb o) (emb_inj o) a o g hm v
  intro i
  simp only [map_poly_cubic,map_weighted_row,he']
  exact hv i

/-- A concrete entrywise specialization of every archived row, not
only the rows of the selected square minor. -/
theorem all_archived_rows (o g : Fin 2) :
    ∃ a : Data (Local o), a.map (emb o)=physical ∧
      ∀ i : Fin 1008, ∀ k : Fin 160,
        eval (point o i) (MvPolynomial.map (mark o)
          (polyRow a g (rowIndex i) k)) =
          CrossCoefficient.operator (CrossCoefficient.witness o g) i k := by
  obtain ⟨a,he,hm⟩ := lift_data o
  refine ⟨a,he,?_⟩
  intro i k
  simp only [point,eval_polyRow,hm,witness_row]

end
end Brent.Paper2.Nonlinear.Agent27RankCoefficient
