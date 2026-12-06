import Brent.Paper2.Nonlinear.MovingOddCoefficientLift
import Brent.Paper2.Nonlinear.CubicObstructionFinal
import Brent.Paper2.Nonlinear.GraphRankOdd

/-! The exact cubic ruling equations, transported through the existing
regular ordered-root ring. Their constant and nilpotent coefficients
come from one characteristic-zero identity. The residue supplies no
vanishing assertion, and both charts retain the original common pivot. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingCubicRulingRows
open scoped BigOperators
open PhysicalSource PhysicalReference FirstJetPath CrossBoundary
open OddJetCoefficients OddInterior OddRankPolynomial
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open ModularRegularAt MovingRootPhysicalTransport MovingReferenceTransport
open RegularOrderedRootJet (localJet)
noncomputable section

section Ring
variable {R : Type*} [CommRing R]

/-- Only these six fields occur in the cubic ruling operator. Filling
its unused fields with zero introduces no boundary or inverse premise. -/
def rulingData (A B O : Matrix (Fin 8) (Fin 8) R) (p l m : R) :
    OddRankPolynomial.Data R :=
  ⟨⟨A,0,0,0,0,0⟩,⟨B,0,0,0,0,0⟩,O,p,l,m,0,0,0,0,0,0⟩

theorem rulingRow_congr (a b : OddRankPolynomial.Data R)
    (hl : a.left.r=b.left.r) (hr : a.right.r=b.right.r)
    (hO : a.om=b.om) (hp : a.p=b.p) (hx : a.l=b.l) (hy : a.m=b.m)
    (q : Bool) (i : Fin 32) (j : Fin 448) :
    rulingRow a q i j=rulingRow b q i j := by
  simp only [rulingRow,rulingM,hl,hr,hO,hp,hx,hy]

end Ring

local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o

def movingData : OddRankPolynomial.Data (DualNumber (L o)) :=
  rulingData (movingR b l (GraphRankJet.dl o))
    (movingR b m (GraphRankJet.dm o))
    ((Om b.physical).map constantJet) (GraphRankJet.c o p)
    (GraphRankJet.leftJet o) (GraphRankJet.rightJet o)

/-- The constant part is literally the archived graph ruling row,
with its original root order, determinant weight and block orientation. -/
theorem moving_row_fst (i : Fin 32) (j : Fin 448) :
    jetFst (rulingRow (movingData o) false i j)=
      rulingRow (GraphRankOdd.graphOddData o).source false i j := by
  rw [rulingRow_map]
  apply rulingRow_congr
  · change (movingR b l (GraphRankJet.dl o)).map jetFst=
      (GraphRankCross.reference o l).r
    rw [GraphRankPhysical.actual_reference]
    rfl
  · change (movingR b m (GraphRankJet.dm o)).map jetFst=
      (GraphRankCross.reference o m).r
    rw [GraphRankPhysical.actual_reference]
    rfl
  · change ((Om b.physical).map constantJet).map jetFst=
      GraphRankCross.sourceOm o
    rw [GraphRankPhysical.sourceOm_binding]
    rfl
  · rfl
  · rfl
  · rfl

/-- The original generic cubic ruling is already unconditional. This
form uses the actual packed remainder, rather than independent slots. -/
theorem generic_cubic_row (i : Fin 32) :
    (∑ j : Fin 448,FinalRemainder.packed base
      (OrderedCoverPhysicalUnits.orderedInput 0 0) firstRoot secondRoot j*
      rulingRow OddRankActual.physical false i j)=0 := by
  change (∑ j : Fin 448,OddClosure.vector j*
    rulingRow OddRankActual.physical false i j)=0
  rw [OddClosure.cubic_row_exact]
  rw [CubicObstruction.actual_cubic_ruling_closure]
  rfl

/-- Every one of the 32 actual cubic ruling contractions vanishes in
the full dual-number algebra. The generic zero is pulled back using
the injective characteristic-zero embedding before applying the jet. -/
theorem actual_full_cubic (i : Fin 32) :
    (∑ j : Fin 448,graphPacked b p l m j*
      rulingRow (movingData o) false i j)=0 := by
  let C := ctx o
  let f := localJet o
  obtain ⟨A,hAe,_⟩ := matrix_lift C (RankReference.left_regular o).r
  obtain ⟨B,hBe,_⟩ := matrix_lift C (RankReference.right_regular o).r
  obtain ⟨O,hOe,_⟩ := matrix_lift C (RankReference.om_regular o)
  let p₀ := lift C (RankReference.ratio_regular o)
  let l₀ := lift C (first_regular o)
  let m₀ := lift C (RankReference.second_regular o)
  let a := rulingData A B O p₀ l₀ m₀
  have hAj : A.map f=movingR b l (GraphRankJet.dl o) := by
    rw [← transportMatrix_of_lift C f _ A hAe]
    exact reference_transport o (first_regular o) (RankReference.left_regular o)
      l (GraphRankJet.dl o) (first_transport o)
  have hBj : B.map f=movingR b m (GraphRankJet.dm o) := by
    rw [← transportMatrix_of_lift C f _ B hBe]
    exact reference_transport o (RankReference.second_regular o)
      (RankReference.right_regular o) m (GraphRankJet.dm o) (second_transport o)
  have hOj : O.map f=(Om b.physical).map constantJet := by
    rw [← transportMatrix_of_lift C f _ O hOe]
    exact omega_transport o
  have hgeneric (j : Fin 448) :
      emb o (rulingRow a false i j)=rulingRow OddRankActual.physical false i j := by
    rw [rulingRow_map]
    apply rulingRow_congr
    · exact hAe
    · exact hBe
    · exact hOe
    · exact lift_emb C (RankReference.ratio_regular o)
    · exact lift_emb C (first_regular o)
    · exact lift_emb C (RankReference.second_regular o)
  have hmoving (j : Fin 448) :
      f (rulingRow a false i j)=rulingRow (movingData o) false i j := by
    rw [rulingRow_map]
    apply rulingRow_congr
    · exact hAj
    · exact hBj
    · exact hOj
    · exact ratio_transport o
    · exact first_transport o
    · exact second_transport o
  obtain ⟨v,hve,hvj⟩ := MovingOddCoefficientLift.packed_lift o
  rw [CrossComplement.graph_ratio o] at hvj
  have he : emb o (∑ j : Fin 448,v j*rulingRow a false i j)=0 := by
    rw [map_sum]
    simp_rw [map_mul,hve,hgeneric]
    exact generic_cubic_row i
  have hj := RegularOrderedRootJet.localJet_zero_of_generic_zero o _ he
  rw [map_sum] at hj
  simp_rw [map_mul,hvj,hmoving] at hj
  exact hj

/-- Constant cubic ruling rows hold before the graph rank argument.
No constant-vector vanishing is used to obtain them. -/
theorem actual_constant_cubic (i : Fin 32) :
    (∑ j : Fin 448,jetFst (graphPacked b p l m j)*
      rulingRow (GraphRankOdd.graphOddData o).source false i j)=0 := by
  have h := congrArg jetFst (actual_full_cubic o i)
  simp only [map_sum,map_mul,map_zero] at h
  simp_rw [moving_row_fst] at h
  exact h

/-- Indices 232 through 263 of the actual 328-row graph operator. -/
theorem actual_constant_rows (i : Fin 328) (hi : 232≤i.val) (hj : i.val<264) :
    (∑ j : Fin 448,jetFst (graphPacked b p l m j)*
      GraphRankOddOperator.row (GraphRankOdd.graphOddData o) 0 0 i j)=0 := by
  have h104 : ¬i.val<104 := by omega
  have h168 : ¬i.val<168 := by omega
  have h232 : ¬i.val<232 := by omega
  simp only [GraphRankOddOperator.row,if_neg h104,if_neg h168,if_neg h232,if_pos hj]
  exact actual_constant_cubic o (Fin.ofNat 32 (i.val-232))

end
end Brent.Paper2.Nonlinear.Receiving.MovingCubicRulingRows
