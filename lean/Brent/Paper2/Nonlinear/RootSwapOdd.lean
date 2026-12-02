import Brent.Paper2.Nonlinear.RootSwapTransport

/-! The opposite odd chart does not need a separate vanishing proof
once the entire left remainder is known. Unlike the cross case, the
mixed cubic ratio need not be assumed: a zero reduced remainder
itself forces equality of the two subtraction multipliers. -/
namespace Brent.Paper2.Nonlinear.RootSwapOdd
open RootSwapTransport
open MarkedDescentRoots MarkedDescentField
open MarkedDescentNaturality MarkedDescentPencils
open Receiving
open Receiving.ActualNumerators Receiving.ActualCrossReduction
open Receiving.FinalRemainder
open Receiving.CrossCommonPivotSwap
open RankSource (base firstRoot secondRoot)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _

def zeroCoeff {L : Type*} [CommRing L] : CubicReduction.Coeff L :=
  ⟨0,0,0,0,0,0,0,0,0⟩

section Algebra
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]

theorem map_zeroCoeff (f : F →+* G) :
    CubicReduction.mapCoeff f (zeroCoeff (L:=F))=zeroCoeff := by
  simp [CubicReduction.mapCoeff,zeroCoeff]

theorem mapCoeff_injective (f : F →+* G) :
    Function.Injective (CubicReduction.mapCoeff f) := by
  intro a b h
  cases a
  cases b
  simpa [CubicReduction.mapCoeff,f.injective.eq_iff] using h

theorem left_vector_zero (n : CubicReduction.Coeff F)
    (h : CubicReduction.vector n 0=0) (hp : n.ccd=0) (hd : n.ddd=0) :
    n=zeroCoeff := by
  have h0 := congrFun h (0 : Fin 7)
  have h1 := congrFun h (1 : Fin 7)
  have h2 := congrFun h (2 : Fin 7)
  have h3 := congrFun h (3 : Fin 7)
  have h4 := congrFun h (4 : Fin 7)
  have h5 := congrFun h (5 : Fin 7)
  have h6 := congrFun h (6 : Fin 7)
  cases n
  simp_all [CubicReduction.vector,zeroCoeff]

theorem reduced_swap_zero (n q : CubicReduction.Coeff F)
    (h0 : q.ccd≠0) (h1 : q.cdd≠0)
    (hz : CubicReduction.reduce n q=zeroCoeff) :
    CubicReduction.reduce (RightChartNumeratorTransport.swapCoeff n) (RightChartNumeratorTransport.swapCoeff q)=zeroCoeff := by
  have he := congrArg (fun a : CubicReduction.Coeff F => a.cdd) hz
  change n.cdd-(n.ccd/q.ccd)*q.cdd=0 at he
  have hh := sub_eq_zero.mp he
  have hm : n.ccd*q.cdd=n.cdd*q.ccd := by
    calc
      n.ccd*q.cdd=((n.ccd/q.ccd)*q.ccd)*q.cdd := by rw [div_mul_cancel₀ _ h0]
      _=((n.ccd/q.ccd)*q.cdd)*q.ccd := by ring
      _=n.cdd*q.ccd := by rw [← hh]
  rw [reduce_swap n q h0 h1 hm,hz] <;> rfl

theorem inverseSlots_map (f : F →+* G) (b : GraphBase F) (l m : F)
    (ch : Fin 2) :
    (fun k => (inverseSlots b l m ch k).map f)=
      inverseSlots (mapGraph f b) (f l) (f m) ch := by
  funext k
  fin_cases ch <;> simp [inverseSlots,inverseAffine_map]

theorem unreduced_map (f : F →+* G) (b : GraphBase F) (v : Input F)
    (l m : F) (ch : Fin 2) (i j : Fin 8) :
    CubicReduction.mapCoeff f (unreduced b v l m ch i j)=
      unreduced (mapGraph f b) (mapInput f v) (f l) (f m) ch i j := by
  unfold unreduced
  rw [commCoeff_map]
  have hn (h : Fin 2) :
      (fun k => (oddAffine (EtaArchive.actualSource b) v l m h k).map f)=
        oddAffine (EtaArchive.actualSource (mapGraph f b)) (mapInput f v)
          (f l) (f m) h := by
    funext k
    rw [oddAffine_map,source_map]
  rw [hn 0,hn 1,inverseSlots_map]

theorem odd_reduced_map (f : F →+* G) (b : GraphBase F) (v : Input F)
    (l m : F) (ch : Fin 2) (i j : Fin 8) :
    CubicReduction.mapCoeff f (reduced b v l m ch i j)=
      reduced (mapGraph f b) (mapInput f v) (f l) (f m) ch i j := by
  unfold reduced
  rw [reduce_map,unreduced_map,chartCoeff_map]

theorem odd_right_zero_of_swapped_left {b : GraphBase F} {v : Input F}
    {l m : F} (o : OpenChart b v l m) (hp : (ActualCubic.chartCoeff b l m).ccd≠0)
    (i j : Fin 8) (hz : reduced b v m l 0 i j=zeroCoeff) :
    reduced b v l m 1 i j=zeroCoeff := by
  have h0 : (ActualCubic.chartCoeff b m l).ccd≠0 := by
    rw [chartCoeff_swap o]
    exact cdd_unit o hp
  have h1 : (ActualCubic.chartCoeff b m l).cdd≠0 := by
    rw [chartCoeff_swap o]
    exact hp
  change CubicReduction.reduce (RightChartNumeratorTransport.rightOdd (EtaArchive.actualSource b)
    v l m i j) (ActualCubic.chartCoeff b l m)=zeroCoeff
  rw [RightChartNumeratorTransport.rightOdd_swap _ _ _ _ o.distinct,chartCoeff_swap o.swapped]
  exact reduced_swap_zero _ _ h0 h1 hz

end Algebra

def leftOddCoefficients : Prop :=
  ∀ k : Fin 7, coefficient base ActualGenericCrossClosure.v
    firstRoot secondRoot 0 k=0

theorem left_remainder_zero (h : leftOddCoefficients) (i j : Fin 8) :
    reduced base ActualGenericCrossClosure.v firstRoot secondRoot 0 i j=zeroCoeff := by
  apply left_vector_zero
  · funext k
    have he := congrFun (congrFun (h k) i) j
    exact he
  · exact CubicReduction.leading_zero _ _ OrderedCoverPhysicalUnits.actual_ccd_nonzero
  · exact left_pure (OrderedCoverPhysicalUnits.actual_openChart 0 0) i j

theorem swapped_left_remainder_zero (h : leftOddCoefficients) (i j : Fin 8) :
    reduced base ActualGenericCrossClosure.v secondRoot firstRoot 0 i j=zeroCoeff := by
  have hz := congrArg (CubicReduction.mapCoeff swapMap) (left_remainder_zero h i j)
  rw [odd_reduced_map,swapMap_base,swapMap_first,swapMap_second,
    swapMap_input,map_zeroCoeff] at hz
  have he := odd_reduced_map genericMap base ActualGenericCrossClosure.v
    secondRoot firstRoot 0 i j
  rw [generic_base_binding,generic_second_binding,generic_first_binding,hz] at he
  apply (mapCoeff_injective genericMap)
  rw [map_zeroCoeff]
  exact he

theorem right_remainder_zero (h : leftOddCoefficients) (i j : Fin 8) :
    reduced base ActualGenericCrossClosure.v firstRoot secondRoot 1 i j=zeroCoeff :=
  odd_right_zero_of_swapped_left (OrderedCoverPhysicalUnits.actual_openChart 0 0)
    OrderedCoverPhysicalUnits.actual_ccd_nonzero i j (swapped_left_remainder_zero h i j)

theorem all_coefficients_of_left (h : leftOddCoefficients)
    (ch : Fin 2) (k : Fin 7) :
    coefficient base ActualGenericCrossClosure.v firstRoot secondRoot ch k=0 := by
  fin_cases ch
  · exact h k
  · ext i j
    unfold coefficient
    rw [right_remainder_zero h i j]
    fin_cases k <;> rfl

/-- The full 448-entry statement follows from its left-chart
half (224 physical parity entries). The existing 448-column rank
certificate is not replaced by a new smaller rank claim. -/
theorem oddZeros_of_left (h : leftOddCoefficients) :
    MarkedDescentChart.OddZeros := by
  change packed base ActualGenericCrossClosure.v firstRoot secondRoot=0
  funext t
  unfold packed
  rw [all_coefficients_of_left h] <;> rfl

/-- Final composition with only one ordered cross axis and one
ordered odd remainder as remaining physical vanishing obligations. -/
theorem dimension_rank_of_left
    (hc : ∀ h : Fin 2,leftMatrix base ActualGenericCrossClosure.v
      firstRoot secondRoot h 0=0) (ho : leftOddCoefficients) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  MarkedDescentFinal.marked_dimension_rank (crossZeros_of_left hc) (oddZeros_of_left ho)

end
end Brent.Paper2.Nonlinear.RootSwapOdd
