import Brent.Paper2.Nonlinear.DerivativeClosureRows

/-! The original weighted derivative equations for either physical odd
slice. The proof retains the complete moving coefficient vector, common
spectral weight, and moving cubic before taking its first derivative. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossJetWeightedRows
open PhysicalSource FirstJetPath CrossBoundary
open JetSpectral (movingData movingData_fst)
open SingleAxisJet DerivativeClosure
open GraphConstant (crossConstant crossConstant_binding)
open OddInterior (polynomialJetAt polyJet_value_C polyJet_tangent_C
  jet_divisibility_constant_zero)
open CrossPolynomialOperator CrossProjectorBinding
open ActualGenericCrossRows (evalEntries)
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original 160-column coefficient vector for either physical odd slice. -/
def packedCross (b : GraphBase K) (p l m : K) (h g : Fin 2) :
    Fin 160 → DualNumber K :=
  packBoundary (fun s k e => fiveDual (movingReduced b p l m h s
    (Fin.ofNat 8 (4*g.val+e.val/4))
    (Fin.ofNat 8 (4*(other g).val+e.val%4))) k)

theorem packedCross_fst (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (j : Fin 160) :
    (packedCross b p l m h g j).fst=crossConstant b p l m h g j :=
  SingleAxisJet.packedOddSlice_fst b p l m h g j

theorem packedCross_snd (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (j : Fin 160) :
    (packedCross b p l m h g j).snd=actualDerivativeVector b p l m h g j :=
  SingleAxisJet.packedOddSlice_snd b p l m h g j

theorem packedCross_constant_zero (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (hQ : (Q b).det≠0)
    (h0 : ActualGenericCrossRows.actualVector b (FirstJetPath.diagonalInput b)
      l m h g=0) (j : Fin 160) :
    (packedCross b p l m h g j).fst=0 :=
  SingleAxisJet.packedOddSlice_constant_zero b p l m h g hQ h0 j

section Ring
variable {T : Type*} [CommRing T]

/-- Each quotient evaluation is exactly the corresponding entry
of the physical selected-slice coefficient vector. -/
theorem mapped_entry (f : JP K →+* T) (b : GraphBase K)
    (p l m : K) (h g s : Fin 2) (e : Fin 16)
    (hDegree : ∀ s i j,
      let n := movingReduced b p l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0) :
    let a := ((movingData b p l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    evalEntries (sample a g c d)
      (fun j => f (MvPolynomial.C (packedCross b p l m h g j))) s e=
      vec (offBlock (mappedReduced f b p l m h s) g) e :=
  DerivativeClosure.mapped_oddSlice_entry f b p l m h g s e hDegree

end Ring

/-- The actual 48 interior templates hold as weighted polynomial
divisibility, not just at the graph rank witness. -/
theorem interior_weighted_divisibility
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (h : Fin 2)
    (hDegree : ∀ s i j,
      let n := movingReduced b (rulingRatio b) l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (g : Fin 2) (i : Fin 48) :
    polyCubic (movingData b (rulingRatio b) l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (packedCross b (rulingRatio b) l m h g j)*
        WeightedCrossRank.weightedRow (movingData b (rulingRatio b) l m)
          g ⟨i.val,by omega⟩ j :=
  DerivativeClosure.oddSlice_interior_weighted_divisibility o hR hO hs hp h hDegree g i

/-- Product-rule transfer for the weighted operator itself.
The derivative of the scalar weight, the spectral matrix, the
monomials, and the moving cubic quotient all disappear for the
proved reason: the full constant coefficient vector is zero. -/
theorem weighted_derivative_divisibility (b : GraphBase K) (p l m : K)
    (h g : Fin 2) (i : Fin 96)
    (hC : polyCubic (physicalData b l m)≠0)
    (h0 : ∀ j,(packedCross b p l m h g j).fst=0)
    (hdiv : polyCubic (movingData b p l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (packedCross b p l m h g j)*
        WeightedCrossRank.weightedRow (movingData b p l m) g i j) :
    polyCubic (physicalData b l m) ∣
      ∑ j : Fin 160,actualDerivativeVector b p l m h g j •
        WeightedCrossRank.weightedRow (physicalData b l m) g i j :=
  DerivativeClosure.oddSlice_weighted_derivative_divisibility b p l m h g i hC h0 hdiv

end
end Brent.Paper2.Nonlinear.Receiving.CrossJetWeightedRows
