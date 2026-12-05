import Brent.Paper2.Nonlinear.GraphMovingCrossClosure
import Brent.Paper2.Nonlinear.MovingReceiverBaseline
import Brent.Paper2.Nonlinear.PfaffianReferenceJetTransport
import Brent.Paper2.Nonlinear.GraphConstantBinding

/-! The 104 interior equations of the original odd derivative operator.
The complete physical coefficient jets satisfy the moving cubic ideal.
Only after that identity is established is its derivative taken; the
operator derivative vanishes because the independently supplied constant
coefficient vector vanishes. No spectral scalar is cancelled in a cubic
quotient, and no extra derivative or interior-row premise is introduced. -/
namespace Brent.Paper2.Nonlinear.GraphOddInteriorClosure
open scoped BigOperators
open Receiving PhysicalSource FirstJetPath CrossBoundary
open OddJetCoefficients OddInterior
open CrossPolynomialOperator (H J q)
open CrossProjectorBinding (Even8)
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "t" => rulingRatio (physicalBase o)
local notation "l" => graphRoot o
local notation "m" => graphOther o

private theorem odd_add {A B : Jet8 (L o)} (ha : Odd8 A) (hb : Odd8 B) :
    Odd8 (A+B) := by
  intro i j hij
  simp only [Matrix.add_apply,ha i j hij,hb i j hij,add_zero]

private theorem odd_sub {A B : Jet8 (L o)} (ha : Odd8 A) (hb : Odd8 B) :
    Odd8 (A-B) := by
  intro i j hij
  simp only [Matrix.sub_apply,ha i j hij,hb i j hij,sub_self]

private theorem odd_smul (a : DualNumber (L o)) {A : Jet8 (L o)} (h : Odd8 A) :
    Odd8 (a • A) := by
  intro i j hij
  simp only [Matrix.smul_apply,h i j hij,smul_zero]

private theorem even_odd {A B : Jet8 (L o)} (ha : Even8 A) (hb : Odd8 B) :
    Odd8 (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i.val/4=k.val/4
  · rw [hb k j (hik.symm.trans hij),mul_zero]
  · rw [ha i k hik,zero_mul]

private theorem receiver_jet_odd (h : Fin 2) :
    Odd8 (dj (R b.physical (ActualNumerators.oddIndex h)) 0) := by
  have hh : 2≤(ActualNumerators.oddIndex h).val := by fin_cases h <;> decide
  have hz := (PhysicalParityTransport.odd_support _).mp (PhysicalParityTransport.receiver_odd b.physical _ hh)
  intro i j hij
  change (⟨R b.physical (ActualNumerators.oddIndex h) i j,0⟩ :
    DualNumber (L o))=0
  rw [hz i j hij]
  rfl

private theorem donor_jet_odd (h : Fin 4) (hh : 2≤h.val) :
    Odd8 (dj (D b.physical h) 0) := by
  have hz := (PhysicalParityTransport.odd_support _).mp (PhysicalParityTransport.donor_odd b.physical h hh)
  intro i j hij
  change (⟨D b.physical h i j,0⟩ : DualNumber (L o))=0
  rw [hz i j hij]
  rfl

private theorem odd_slot_odd (a : Fin 4 → DualNumber (L o)) (h : Fin 2) :
    Odd8 (oddSlotJet b t a h) := by
  have he := JetSpectral.epsL_even b t (GraphAxis.physical_graph_donor o)
    (GraphAxis.physical_graph_Q o)
  have h2 := donor_jet_odd o 2 (by decide)
  have h3 := donor_jet_odd o 3 (by decide)
  fin_cases h
  · exact odd_add o (odd_smul o _ (receiver_jet_odd o 0))
      (even_odd o he (odd_add o (odd_smul o _ h2) (odd_smul o _ h3)))
  · exact odd_add o (odd_smul o _ (receiver_jet_odd o 1))
      (even_odd o he (odd_sub o (odd_smul o _ h2) (odd_smul o _ h3)))

/-- Every actual affine odd coefficient retains its physical parity
in both components of the dual number. -/
theorem actual_odd_affine_odd (h : Fin 2) (k : Fin 3) :
    Odd8 (physicalOddAffine b t l m h k) := by
  rw [← OddJetSlotBinding.moving_affine_binding b t l m
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹).distinct h]
  fin_cases k
  · exact receiver_jet_odd o h
  · exact odd_slot_odd o _ h
  · exact odd_slot_odd o _ h

/-- The inverse coefficients are even as full archive jets. The
linear inverse coefficient is extracted from its values at zero and
one; no inverse derivative is discarded. -/
theorem actual_inverse_affine_even (ch : Fin 2) (k : Fin 3) :
    Even8 (inverseAffineJet b t l m ch k) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hl (c : DualNumber (L o)) :=
    (JetSpectral.moving_reference_even b op.graph.physical l (rootDot t l m) c
      (GraphAxis.physical_graph_donor o) op.refL op.gramL).2
  have hm (c : DualNumber (L o)) :=
    (JetSpectral.moving_reference_even b op.graph.physical m (rootDot t m l) c
      (GraphAxis.physical_graph_donor o) op.refR op.gramR).2
  have hL0 : Even8 (movingJ0 b l (rootDot t l m)) := by
    simpa only [J,JetSpectral.movingRef,zero_smul,add_zero] using hl 0
  have hM0 : Even8 (movingJ0 b m (rootDot t m l)) := by
    simpa only [J,JetSpectral.movingRef,zero_smul,add_zero] using hm 0
  have hL1 : Even8 (movingJ1 b l (rootDot t l m)) := by
    simpa only [J,JetSpectral.movingRef,one_smul,zero_smul,add_zero,
      add_sub_cancel_left] using JetSpectral.even_sub_jet (hl 1) (hl 0)
  have hM1 : Even8 (movingJ1 b m (rootDot t m l)) := by
    simpa only [J,JetSpectral.movingRef,one_smul,zero_smul,add_zero,
      add_sub_cancel_left] using JetSpectral.even_sub_jet (hm 1) (hm 0)
  have h0 : Even8 (0 : Jet8 (L o)) := by intro i j hij; rfl
  rw [PfaffianReferenceJetTransport.actual_inverse_affine o ch]
  fin_cases ch <;> fin_cases k <;>
    first | exact hL0 | exact hL1 | exact hM0 | exact hM1 | exact h0

theorem actual_cubic_pure_zero :
    (cubicJet b t l m).ccc=0 ∧ (cubicJet b t l m).ddd=0 := by
  rw [PfaffianReferenceJetTransport.cubicJet_moving]
  exact DerivativeDescent.graph_moving_cubic_pure_zero o
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹)

theorem actual_cubic_pivot_nonzero : (cubicJet b t l m).ccd.fst≠0 := by
  rw [CrossComplement.graph_ratio]
  exact OddDerivative.graph_cubic_jet_pivot o

theorem actual_baseline_products (ch : Fin 2) :
    physicalOddAffine b t l m 0 0*inverseAffineJet b t l m ch 0*
        physicalOddAffine b t l m 1 0=
      physicalOddAffine b t l m 1 0*inverseAffineJet b t l m ch 0*
        physicalOddAffine b t l m 0 0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [PfaffianReferenceJetTransport.actual_inverse_affine o ch]
  fin_cases ch
  · exact MovingReceiverBaseline.moving_odd_products b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      l (rootDot t l m) op.refL 2 3
  · exact MovingReceiverBaseline.moving_odd_products b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      m (rootDot t m l) op.refR 2 3

/-- The odd archive cubic is the exact moving determinant equation
used for the independently established cross identities. -/
theorem actual_cubic_polynomial_binding :
    graphCubicPoly b t l m=
      CrossPolynomialOperator.polyCubic (JetSpectral.movingData b t l m) := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  rw [graphCubicPoly,PfaffianReferenceJetTransport.cubicJet_moving]
  exact (SingleAxisJet.moving_cubic_polynomial_binding b op.graph.physical
    op.donor op.Qunit op.intertwiner t l m op.distinct
    (GraphAxis.physical_graph_sum o) (GraphAxis.physical_graph_prod o)
    op.gramL op.gramR).symm

private theorem mapped_numerator
    {A : Type*} [CommRing A] (f : GP (L o) →+* A) (h : Fin 2) :
    (DerivativeClosure.polynomialOdd b t l m h).map f=
      jetAffine (f.comp MvPolynomial.C) (physicalOddAffine b t l m h)
        (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) := by
  rw [DerivativeClosure.polynomialOdd,
    OddJetSlotBinding.moving_affine_binding b t l m
      (GraphAxis.physical_graph_chart o 0 b.A⁻¹).distinct h]
  simp only [ringAffine,jetAffine,Matrix.map_add,Matrix.map_smul,Matrix.map_map]
  rfl

/-- All 104 complete first-jet interior equations hold in the actual
moving cubic quotient, before constant or derivative extraction. -/
theorem actual_point_rows :
    (pointMatrix (graphSample (graphConstants b t l m) b t l m
      (graphCoord b t l m 0) (graphCoord b t l m 1))).mulVec
      (fun j => graphConstants b t l m (graphPacked b t l m j))=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  let f := Ideal.Quotient.mk (graphCubicIdeal b t l m)
  have hz : f (CrossPolynomialOperator.polyCubic
      (JetSpectral.movingData b t l m))=0 := by
    rw [← actual_cubic_polynomial_binding o]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
  have hp := DerivativeClosure.mapped_physical_pair f op
    (GraphAxis.physical_graph_omega o) (GraphAxis.physical_graph_sum o)
    (GraphAxis.physical_graph_prod o) hz
  have hx (h : Fin 2) := GraphMovingCrossClosure.actual_mapped_crosses o f hz h
  dsimp only at hp hx
  have hleft : (graphReference b t l m).map (graphConstants b t l m)=
      (((JetSpectral.movingData b t l m).map
        (MvPolynomial.C : DualNumber (L o) →+* GP (L o))).map f).left := by
    rw [PfaffianReferenceJetTransport.actual_graph_reference_left]
    rfl
  have hright : (graphReference b t m l).map (graphConstants b t l m)=
      (((JetSpectral.movingData b t l m).map
        (MvPolynomial.C : DualNumber (L o) →+* GP (L o))).map f).right := by
    rw [PfaffianReferenceJetTransport.actual_graph_reference_right]
    rfl
  apply graph_actual_point_rows (graphConstants b t l m) b t l m
    (actual_cubic_pivot_nonzero o) (actual_cubic_pure_zero o).1
    (actual_cubic_pure_zero o).2 (actual_baseline_products o)
    (actual_odd_affine_odd o) (actual_inverse_affine_even o)
    (graphCoord b t l m 0) (graphCoord b t l m 1) (graph_cubic_zero b t l m)
  · rw [hleft]
    exact hp.evenH
  · rw [hright]
    exact hp.evenB
  · rw [hright]
    exact hp.BI
  · intro h
    rw [hleft,hright]
    have he := (hx h).1
    rw [mapped_numerator] at he
    exact he
  · intro h
    rw [hleft,hright]
    have he := (hx h).2
    rw [mapped_numerator] at he
    exact he

theorem actual_interior_divisibility (i : Fin 104) :
    graphCubicPoly b t l m ∣
      ∑ j : Fin 448,MvPolynomial.C (graphPacked b t l m j)*graphPolyRow b t l m i j :=
  graph_interior_divisibility b t l m (actual_point_rows o) i

/-- Specialization of the cubic retains the original graph equation. -/
theorem actual_cubic_value (i : Fin 328) (hi : i.val<104) :
    MvPolynomial.map (dualJetAt (K:=L o)).value (graphCubicPoly b t l m)=
      GraphRankOddOperator.polyEquation (GraphRankOdd.graphOddData o) i := by
  rw [GraphConstant.odd_interior_equation_binding o
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹) i hi]
  have hc := OddDerivative.cubic_jet_value b t l m
  rw [← hc]
  simp only [graphCubicPoly,ActualCrossQuotient.cubicPoly,CubicReduction.eval,
    CubicReduction.mapCoeff,map_add,map_mul,map_pow,MvPolynomial.map_C,
    MvPolynomial.map_X]
  rfl

/-- Exact row-order binding to the original 328-template graph operator. -/
theorem actual_poly_row_value (i : Fin 328) (hi : i.val<104) (j : Fin 448) :
    MvPolynomial.map (dualJetAt (K:=L o)).value
      (graphPolyRow b t l m ⟨i.val,hi⟩ j)=
      GraphRankOddOperator.polyRow (GraphRankOdd.graphOddData o) i j := by
  rw [GraphConstant.odd_interior_row_binding o i hi j]
  let C : L o →+* P (L o) := MvPolynomial.C
  have hf : (MvPolynomial.map (σ:=Fin 2) jetFst).comp MvPolynomial.C=C.comp jetFst := by
    ext x
    simp [C]
  change MvPolynomial.map jetFst (graphPolyRow b t l m ⟨i.val,hi⟩ j)=_
  rw [graphPolyRow,OddJetCoefficient.map_pointRow,graph_sample_map,hf]
  simp only [MvPolynomial.map_X]
  have hleft : (graphReference b t l m).map (C.comp jetFst)=
      (CrossPolynomialOperator.physicalRef b l).map C := by
    rw [PfaffianReferenceJetTransport.actual_graph_reference_left,
      ← JetSpectral.movingRef_fst b l (rootDot t l m)]
    rfl
  have hright : (graphReference b t m l).map (C.comp jetFst)=
      (CrossPolynomialOperator.physicalRef b m).map C := by
    rw [PfaffianReferenceJetTransport.actual_graph_reference_right,
      ← JetSpectral.movingRef_fst b m (rootDot t m l)]
    rfl
  rw [graphSample,hleft,hright]
  rfl

/-- The constant interior rows are independent of odd derivative
vanishing and can be used to discharge the constant-vector input below. -/
theorem actual_constant_interior (i : Fin 328) (hi : i.val<104) :
    GraphRankOddOperator.polyEquation (GraphRankOdd.graphOddData o) i ∣
      ∑ j : Fin 448,GraphConstant.oddConstant o j •
        GraphRankOddOperator.polyRow (GraphRankOdd.graphOddData o) i j := by
  apply GraphConstant.oddConstant_interior o
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹)
    (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
    (fun h => funext (GraphCertificate.actual_graph_left_zero o h))
    (fun h => funext (GraphCertificate.actual_graph_right_zero o h)) i hi

/-- The only remaining input is independent constant-vector vanishing.
The complete moving operator and moving cubic are differentiated before
that proved zero vector removes their derivative terms. -/
theorem actual_derivative_interior
    (hconstant : ∀ j : Fin 448,(graphPacked b (GraphRankJet.p o) l m j).fst=0)
    (i : Fin 328) (hi : i.val<104) :
    GraphRankOddOperator.polyEquation (GraphRankOdd.graphOddData o) i ∣
      ∑ j : Fin 448,GraphRankElimination.oddDerivative o j •
        GraphRankOddOperator.polyRow (GraphRankOdd.graphOddData o) i j := by
  have h0 : ∀ j : Fin 448,(graphPacked b t l m j).fst=0 := by
    simpa only [CrossComplement.graph_ratio o] using hconstant
  have he := graph_derivative_divisibility_of_pivot b t l m
    (actual_point_rows o) (actual_cubic_pivot_nonzero o) h0 ⟨i.val,hi⟩
  have hv : derivativeVector b t l m=GraphRankElimination.oddDerivative o := by
    rw [CrossComplement.graph_ratio]
    rfl
  simpa only [actual_cubic_value o i hi,actual_poly_row_value o i hi,hv,
    MvPolynomial.smul_eq_C_mul] using he

end
end Brent.Paper2.Nonlinear.GraphOddInteriorClosure
