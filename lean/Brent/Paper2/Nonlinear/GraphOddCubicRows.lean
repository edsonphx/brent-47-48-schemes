import Brent.Paper2.Nonlinear.MovingOddReducedCoefficientTransport
import Brent.Paper2.Nonlinear.GraphOddConstantClosure

/-! Lift and differentiate the unconditional original cubic ruling
identity.  The moving determinant weights and Gram rows are retained
in the dual identity; the actual constant odd vector removes their
product-rule contributions from the 32 derivative rows. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddCubicRows
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open CrossComplement (graph_ratio)
open RegularOrderedRootJet (localJet)
open ModularRegularAt MovingReferenceTransport MovingRootPhysicalTransport
open OddInterior
open GraphRankOdd (graphOddData)
open GraphRankOddOperator (row)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

section Ring
variable {R : Type*} [CommRing R]

/-- The cubic ruling rows use only these six pieces of source data. -/
def rulingData (A B O : Matrix (Fin 8) (Fin 8) R) (p l m : R) :
    OddRankPolynomial.Data R :=
  ⟨⟨A,0,0,0,0,0⟩,⟨B,0,0,0,0,0⟩,O,p,l,m,0,0,0,0,0,0⟩

theorem ruling_row_ext (a b : OddRankPolynomial.Data R)
    (hL : a.left.r=b.left.r) (hR : a.right.r=b.right.r)
    (hO : a.om=b.om) (hp : a.p=b.p) (hl : a.l=b.l) (hm : a.m=b.m)
    (i : Fin 32) (j : Fin 448) :
    OddRankPolynomial.rulingRow a false i j=OddRankPolynomial.rulingRow b false i j := by
  simp only [OddRankPolynomial.rulingRow,OddRankPolynomial.rulingM,
    if_true,if_false,hL,hR,hO,hp,hl,hm]

end Ring

local notation "b" => physicalBase o
local notation "p" => rulingRatio b
local notation "l" => graphRoot o
local notation "m" => graphOther o

def movingRulingData : OddRankPolynomial.Data (DualNumber (L o)) :=
  rulingData (movingR b l (rootDot p l m)) (movingR b m (rootDot p m l))
    (dj (Om b.physical) 0) (constantJet p) (rootJet p l m) (rootJet p m l)

/-- The constant part of each moving ruling row is the exact row
of the archived graph operator. -/
theorem moving_ruling_row_value (i : Fin 32) (j : Fin 448) :
    (OddRankPolynomial.rulingRow (movingRulingData o) false i j).fst=
      OddRankPolynomial.rulingRow (graphOddData o).source false i j := by
  change jetFst (OddRankPolynomial.rulingRow (movingRulingData o) false i j)=_
  rw [OddRankPolynomial.rulingRow_map]
  apply ruling_row_ext
  · change (movingR b l (rootDot p l m)).map jetFst=
      (GraphRankCross.graphData o).left.r
    rw [GraphRankPhysical.actual_cross_data]
    change (dj _ _).map jetFst=_
    rw [jetFst_dj]
    rfl
  · change (movingR b m (rootDot p m l)).map jetFst=
      (GraphRankCross.graphData o).right.r
    rw [GraphRankPhysical.actual_cross_data]
    change (dj _ _).map jetFst=_
    rw [jetFst_dj]
    rfl
  · change (dj (Om b.physical) 0).map jetFst=GraphRankCross.sourceOm o
    rw [jetFst_dj,GraphRankPhysical.sourceOm_binding]
  · exact graph_ratio o
  · rfl
  · rfl

/-- The six data actually used in the ruling rows have one common
regular lift with the original generic and full moving values. -/
theorem ruling_data_lift :
    ∃ a : OddRankPolynomial.Data (Local o),
      (∀ i j,emb o (OddRankPolynomial.rulingRow a false i j)=
        OddRankPolynomial.rulingRow OddRankActual.physical false i j) ∧
      (∀ i j,localJet o (OddRankPolynomial.rulingRow a false i j)=
        OddRankPolynomial.rulingRow (movingRulingData o) false i j) := by
  let C := ctx o
  let f := localJet o
  obtain ⟨R,hRe,_⟩ := matrix_lift C (RankReference.left_regular o).r
  obtain ⟨S,hSe,_⟩ := matrix_lift C (RankReference.right_regular o).r
  obtain ⟨O,hOe,_⟩ := matrix_lift C (RankReference.om_regular o)
  let t := lift C (RankReference.ratio_regular o)
  let x := lift C (first_regular o)
  let y := lift C (RankReference.second_regular o)
  have hte : emb o t=rulingRatio base := lift_emb C (RankReference.ratio_regular o)
  have hxe : emb o x=firstRoot := lift_emb C (first_regular o)
  have hye : emb o y=secondRoot := lift_emb C (RankReference.second_regular o)
  have htj : f t=constantJet p := by
    change transport C f (RankReference.ratio_regular o)=_
    rw [ratio_transport,← graph_ratio]
    rfl
  have hxj : f x=rootJet p l m := left_root_transport o
  have hyj : f y=rootJet p m l := right_root_transport o
  have hRj : R.map f=movingR b l (rootDot p l m) := by
    rw [← transportMatrix_of_lift C f _ R hRe]
    exact reference_transport o (first_regular o) (RankReference.left_regular o)
      _ _ (left_root_transport o)
  have hSj : S.map f=movingR b m (rootDot p m l) := by
    rw [← transportMatrix_of_lift C f _ S hSe]
    exact reference_transport o (RankReference.second_regular o) (RankReference.right_regular o)
      _ _ (right_root_transport o)
  have hOj : O.map f=dj (Om b.physical) 0 := by
    rw [← transportMatrix_of_lift C f _ O hOe,omega_transport]
    rfl
  refine ⟨rulingData R S O t x y,?_,?_⟩
  · intro i j
    rw [OddRankPolynomial.rulingRow_map]
    apply ruling_row_ext
    · exact hRe
    · exact hSe
    · exact hOe
    · exact hte
    · exact hxe
    · exact hye
  · intro i j
    rw [OddRankPolynomial.rulingRow_map]
    apply ruling_row_ext
    · exact hRj
    · exact hSj
    · exact hOj
    · exact htj
    · exact hxj
    · exact hyj

/-- Every original cubic ruling row vanishes as a complete dual
identity, before the determinant weights are differentiated. -/
theorem actual_cubic_jet_rows (i : Fin 32) :
    (∑ j : Fin 448,graphPacked b (GraphRankJet.p o) l m j*
      OddRankPolynomial.rulingRow (movingRulingData o) false i j)=0 := by
  obtain ⟨w,hwe,hwj⟩ := MovingOddReducedCoefficientTransport.packed_lift o
  obtain ⟨a,hae,haj⟩ := ruling_data_lift o
  have hz : (∑ j : Fin 448,w j*OddRankPolynomial.rulingRow a false i j)=0 := by
    apply emb_inj o
    simp only [map_sum,map_mul,map_zero,hwe,hae]
    have h := OddClosure.cubic_row_exact i
    rw [CubicObstruction.actual_cubic_ruling_closure] at h
    exact h
  have ht := congrArg (localJet o) hz
  simpa only [map_sum,map_mul,map_zero,hwj,haj] using ht

theorem actual_cubic_derivative_eval (i : Fin 32) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      OddRankPolynomial.rulingRow (graphOddData o).source false i j)=0 := by
  have hz := congrArg (BoundaryJet.tangentHom (A:=L o)) (actual_cubic_jet_rows o i)
  rw [map_sum,map_zero] at hz
  have he (j : Fin 448) :
      BoundaryJet.tangentHom (graphPacked b (GraphRankJet.p o) l m j*
        OddRankPolynomial.rulingRow (movingRulingData o) false i j)=
      GraphRankElimination.oddDerivative o j*
        OddRankPolynomial.rulingRow (graphOddData o).source false i j := by
    have hj := congrFun (graphPacked_snd b (GraphRankJet.p o) l m) j
    change (graphPacked b (GraphRankJet.p o) l m j).snd=
      GraphRankElimination.oddDerivative o j at hj
    change (graphPacked b (GraphRankJet.p o) l m j*
      OddRankPolynomial.rulingRow (movingRulingData o) false i j).snd=_
    simp only [DualNumber.snd_mul,smul_eq_mul,
      GraphOddConstantClosure.actual_packed_constant_zero o j,
      zero_mul,zero_add,moving_ruling_row_value,hj]
    exact mul_comm _ _
  simpa only [he] using hz

theorem actual_cubic_derivative_rows (i : Fin 328)
    (hi : 232≤i.val) (hj : i.val<264) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      row (graphOddData o) 0 0 i j)=0 := by
  have h0 : ¬i.val<104 := by omega
  have h1 : ¬i.val<168 := by omega
  have h2 : ¬i.val<232 := by omega
  simp only [row,if_neg h0,if_neg h1,if_neg h2,if_pos hj]
  exact actual_cubic_derivative_eval o (Fin.ofNat 32 (i.val-232))

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddCubicRows
