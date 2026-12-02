import Brent.Paper2.Nonlinear.JetSpectralSwap
import Brent.Paper2.Nonlinear.GraphConstantCross
import Brent.Paper2.Nonlinear.OddInteriorGraphPolynomial
import Brent.Paper2.Nonlinear.WeightedCyclicCompletionSingleAxis

/-! Exact differentiation of the 160-column cross operator for either
original physical odd slice.  The chart indeterminates are held fixed in the
polynomial jet, and the derivative of the moving cubic is retained
until the constant quotient is proved zero. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingleAxisJet
open scoped BigOperators
open PhysicalSource CrossBoundary ActualCrossReduction
open JetSpectral (movingData movingData_fst)
open GraphConstant (crossConstant crossConstant_binding)
open OddInterior (polynomialJetAt polyJet_value_C polyJet_tangent_C
  graph_polyJet_value_eq jet_divisibility_constant_zero dualJetAt)
open CrossPolynomialOperator
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def fiveDual (n : CubicReduction.Coeff (DualNumber K)) :
    Fin 5 → DualNumber K :=
  ![n.c,n.d,n.cc,n.cd,n.dd]

theorem fiveDual_fst (n : CubicReduction.Coeff (DualNumber K)) (k : Fin 5) :
    (fiveDual n k).fst=fiveVector (CubicReduction.mapCoeff jetFst n) k := by
  fin_cases k <;> rfl

theorem fiveDual_snd (n : CubicReduction.Coeff (DualNumber K)) (k : Fin 5) :
    (fiveDual n k).snd=jetFive n k := by
  fin_cases k <;> rfl

/-- The moving physical coefficient vector for either original odd slice. -/
def packedOddSlice (b : GraphBase K) (p l m : K) (h g : Fin 2) :
    Fin 160 → DualNumber K :=
  packBoundary (fun s k e => fiveDual (movingReduced b p l m h s
    (Fin.ofNat 8 (4*g.val+e.val/4))
    (Fin.ofNat 8 (4*(other g).val+e.val%4))) k)

theorem packedOddSlice_fst (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (j : Fin 160) :
    (packedOddSlice b p l m h g j).fst=crossConstant b p l m h g j := by
  unfold packedOddSlice crossConstant packBoundary
  rcases columnsEquiv.symm j with ⟨s,k,e⟩
  exact fiveDual_fst _ k

theorem packedOddSlice_snd (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (j : Fin 160) :
    (packedOddSlice b p l m h g j).snd=actualDerivativeVector b p l m h g j := by
  unfold packedOddSlice actualDerivativeVector packBoundary derivativeEntries
  rcases columnsEquiv.symm j with ⟨s,k,e⟩
  exact fiveDual_snd _ k

theorem packedOddSlice_constant_zero (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (hQ : (Q b).det≠0)
    (h0 : ActualGenericCrossRows.actualVector b (FirstJetPath.diagonalInput b)
      l m h g=0) (j : Fin 160) :
    (packedOddSlice b p l m h g j).fst=0 := by
  rw [packedOddSlice_fst,crossConstant_binding b p l m h g hQ,h0]
  rfl

/-- The first-slice specialization used by the original single-axis interface. -/
abbrev firstPacked (b : GraphBase K) (p l m : K) (g : Fin 2) :
    Fin 160 → DualNumber K := packedOddSlice b p l m 0 g

theorem firstPacked_fst (b : GraphBase K) (p l m : K) (g : Fin 2)
    (j : Fin 160) :
    (firstPacked b p l m g j).fst=crossConstant b p l m 0 g j :=
  packedOddSlice_fst b p l m 0 g j

theorem firstPacked_snd (b : GraphBase K) (p l m : K) (g : Fin 2)
    (j : Fin 160) :
    (firstPacked b p l m g j).snd=actualDerivativeVector b p l m 0 g j :=
  packedOddSlice_snd b p l m 0 g j

theorem firstPacked_constant_zero (b : GraphBase K) (p l m : K) (g : Fin 2)
    (hQ : (Q b).det≠0)
    (h0 : ActualGenericCrossRows.actualVector b (FirstJetPath.diagonalInput b)
      l m 0 g=0) (j : Fin 160) :
    (firstPacked b p l m g j).fst=0 :=
  packedOddSlice_constant_zero b p l m 0 g hQ h0 j

theorem polynomial_value_eq (a : MvPolynomial (Fin 2) (DualNumber K)) :
    (polynomialJetAt (K:=K)).value a=MvPolynomial.map jetFst a := by
  rw [graph_polyJet_value_eq]
  have he : (dualJetAt (K:=K)).value=jetFst := by
    ext z
    rfl
  rw [he]

theorem moving_row_value (b : GraphBase K) (p l m : K) (g : Fin 2)
    (i : Fin 96) (j : Fin 160) :
    (polynomialJetAt (K:=K)).value (polyRow (movingData b p l m) g i j)=
      polyRow (physicalData b l m) g i j := by
  rw [polynomial_value_eq,RankCoefficient.map_poly_row,movingData_fst]

theorem moving_cubic_value (b : GraphBase K) (p l m : K) :
    (polynomialJetAt (K:=K)).value (polyCubic (movingData b p l m))=
      polyCubic (physicalData b l m) := by
  rw [polynomial_value_eq,RankCoefficient.map_poly_cubic,movingData_fst]

/-- The exact dual polynomial divisibility transports to the
actual characteristic-zero derivative row.  This is not the
assertion that a modular tangent row happens to vanish. -/
theorem first_derivative_divisibility (b : GraphBase K) (p l m : K)
    (g : Fin 2) (i : Fin 96)
    (hC : polyCubic (physicalData b l m)≠0)
    (h0 : ∀ j,(firstPacked b p l m g j).fst=0)
    (h : polyCubic (movingData b p l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (firstPacked b p l m g j)*
        polyRow (movingData b p l m) g i j) :
    polyCubic (physicalData b l m) ∣
      ∑ j : Fin 160,actualDerivativeVector b p l m 0 g j •
        polyRow (physicalData b l m) g i j := by
  have e := jet_divisibility_constant_zero (polynomialJetAt (K:=K))
    (polyCubic (movingData b p l m))
    (polyRow (movingData b p l m) g i)
    (fun j => MvPolynomial.C (firstPacked b p l m g j)) h
    (by rwa [moving_cubic_value])
    (fun j => by rw [polyJet_value_C,h0 j,map_zero])
  simpa only [moving_cubic_value,moving_row_value,polyJet_tangent_C,
    firstPacked_snd,MvPolynomial.smul_eq_C_mul] using e

/-- Any exact quotient equation on the moving cubic is sufficient
for the preceding derivative transfer.  No domain structure of
the dual-number ring or its cubic quotient is used. -/
theorem first_divisibility_of_quotient (b : GraphBase K) (p l m : K)
    (g : Fin 2) (i : Fin 96)
    (h : Ideal.Quotient.mk (Ideal.span {polyCubic (movingData b p l m)})
      (∑ j : Fin 160,MvPolynomial.C (firstPacked b p l m g j)*
        polyRow (movingData b p l m) g i j)=0) :
    polyCubic (movingData b p l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (firstPacked b p l m g j)*
        polyRow (movingData b p l m) g i j :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

end
end Brent.Paper2.Nonlinear.Receiving.SingleAxisJet
