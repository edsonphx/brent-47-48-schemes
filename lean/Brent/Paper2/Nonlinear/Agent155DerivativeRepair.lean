import Brent.Paper2.Nonlinear.Agent131WeightedRankClosure
import Brent.Paper2.Nonlinear.Agent59JetSpectralCubic
import Brent.Paper2.Nonlinear.Agent143DerivativeDescentGraph

/-! Agent 119: exact same-parity vanishing of the physical moving
cross coefficients.  This works in the dual ring itself, before
taking either component or reducing by the moving cubic.  In
particular, the diagonal raw and degree premises need only be
checked on the two off-diagonal 4 by 4 blocks. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent155DerivativeRepair
open PhysicalSource FirstJetPath Agent26CrossBoundary ActualCrossReduction
open Agent59JetSpectral
open CrossProjectorBinding (Even8 even8_mul)
open PhysicalReference (refR rulingRatio)
open scoped BigOperators
noncomputable section

section Ring
variable {T : Type*} [CommRing T]
local notation "M" => Matrix (Fin 8) (Fin 8) T

def OddSupport (A : M) : Prop :=
  ∀ i j : Fin 8, i.val/4=j.val/4 → A i j=0

theorem odd_add {A B : M} (ha : OddSupport A) (hb : OddSupport B) :
    OddSupport (A+B) := by
  intro i j h
  simp [Matrix.add_apply,ha i j h,hb i j h]

theorem odd_sub {A B : M} (ha : OddSupport A) (hb : OddSupport B) :
    OddSupport (A-B) := by
  intro i j h
  simp [Matrix.sub_apply,ha i j h,hb i j h]

theorem odd_smul (a : T) {A : M} (ha : OddSupport A) :
    OddSupport (a • A) := by
  intro i j h
  simp [Matrix.smul_apply,ha i j h]

theorem even_odd {A B : M} (ha : Even8 A) (hb : OddSupport B) :
    OddSupport (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : i.val/4=k.val/4
  · rw [hb k j (h.symm.trans hij),mul_zero]
  · rw [ha i k h,zero_mul]

theorem odd_even {A B : M} (ha : OddSupport A) (hb : Even8 B) :
    OddSupport (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k.val/4=j.val/4
  · rw [ha i k (hij.trans h.symm),zero_mul]
  · rw [hb k j h,mul_zero]

def zeroCoeff (T : Type*) [Zero T] : CubicReduction.Coeff T :=
  ⟨0,0,0,0,0,0,0,0,0⟩

/-- All nine coefficients vanish, not just the five retained
by the cross-rank operator. -/
theorem ringComm_same_block (A B C : Fin 3 → M)
    (ha : ∀ k, Even8 (A k)) (hb : ∀ k, Even8 (B k))
    (hc : ∀ k, OddSupport (C k))
    (i j : Fin 8) (hij : i.val/4=j.val/4) :
    ringComm A B C i j=zeroCoeff T := by
  have hL (a b c : Fin 3) : (A a*B b*C c) i j=0 :=
    even_odd (even8_mul (ha a) (hb b)) (hc c) i j hij
  have hR (a b c : Fin 3) : (C a*B b*A c) i j=0 :=
    odd_even (odd_even (hc a) (hb b)) (ha c) i j hij
  simp [ringComm,ringDiff,ringTriple,zeroCoeff,hL,hR]

end Ring

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem dj_odd (A : M8 (K:=K)) (ha : Worker11.odd A) :
    OddSupport (dj A 0) := by
  intro i j hij
  change (⟨A i j,0⟩ : DualNumber K)=0
  rw [(Worker11.odd_support A).mp ha i j hij]
  rfl

theorem moving_odd_support (b : GraphBase K) (p l m : K)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h : Fin 2) (k : Fin 3) :
    OddSupport (movingOddAffine b p l m h k) := by
  have hR : OddSupport (dj (R b.physical (ActualNumerators.oddIndex h)) 0) :=
    dj_odd _ (Worker11.receiver_odd _ _ (by fin_cases h <;> decide))
  have h2 : OddSupport (dj (D b.physical 2) 0) :=
    dj_odd _ (Worker11.donor_odd _ _ (by decide))
  have h3 : OddSupport (dj (D b.physical 3) 0) :=
    dj_odd _ (Worker11.donor_odd _ _ (by decide))
  have hslot (a : Fin 4 → DualNumber K) : OddSupport (oddSlotJet b p a h) := by
    unfold oddSlotJet
    apply odd_add (odd_smul _ hR)
    apply even_odd (epsL_even b p hd hQ)
    fin_cases h
    · simpa using odd_add (odd_smul (a 1) h2) (odd_smul (a 2) h3)
    · simpa using odd_sub (odd_smul (a 3) h2) (odd_smul (a 1) h3)
  fin_cases k
  · exact hR
  · exact hslot _
  · exact hslot _

theorem moving_even_support (b : GraphBase K) (u : UnitOpen b.physical)
    (p x y : K) (hd : (D b.physical 1).det≠0)
    (hr : (refR b x).det≠0)
    (hl : ((refR b x).transpose*Om b.physical).det≠0)
    (r : Bool) (k : Fin 3) :
    Even8 (movingEvenAffine b p x y r k) ∧
      Even8 (movingInverseAffine b p x y r k) := by
  let dx := rootDot p x y
  have h0 := moving_reference_even b u x dx 0 hd hr hl
  have h1 := moving_reference_even b u x dx 1 hd hr hl
  have hR : Even8 (movingR b x dx) := by
    simpa [CrossPolynomialOperator.H,movingRef] using h0.1
  have hJ : Even8 (movingJ0 b x dx) := by
    simpa [CrossPolynomialOperator.J,movingRef] using h0.2
  have hU : Even8 (movingU b x dx) := by
    have e : Even8 (movingR b x dx+movingU b x dx) := by
      simpa [CrossPolynomialOperator.H,movingRef] using h1.1
    have e' := even_sub_jet e hR
    simpa only [add_comm (movingR b x dx) (movingU b x dx),
      add_sub_cancel_right] using e'
  have hV : Even8 (movingJ1 b x dx) := by
    have e : Even8 (movingJ0 b x dx+movingJ1 b x dx) := by
      simpa [CrossPolynomialOperator.J,movingRef] using h1.2
    have e' := even_sub_jet e hJ
    simpa only [add_comm (movingJ0 b x dx) (movingJ1 b x dx),
      add_sub_cancel_right] using e'
  have hz : Even8 (0 : Jet8 K) := by intro i j h; rfl
  cases r <;> fin_cases k <;>
    simp [movingEvenAffine,movingInverseAffine,show rootDot p x y=dx from rfl,
      hR,hJ,hU,hV,hz]

/-- Physical numerator vanishing in every same-parity entry.  No
graph constant, archive binding or moving-degree premise is used. -/
theorem moving_raw_same_block (b : GraphBase K) (u : UnitOpen b.physical)
    (p l m : K) (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (hl : (refR b l).det≠0) (hm : (refR b m).det≠0)
    (hgl : ((refR b l).transpose*Om b.physical).det≠0)
    (hgm : ((refR b m).transpose*Om b.physical).det≠0)
    (h s : Fin 2) (i j : Fin 8) (hij : i.val/4=j.val/4) :
    movingRaw b p l m h s i j=zeroCoeff (DualNumber K) := by
  have ho := moving_odd_support b p l m hd hQ h
  fin_cases s
  · simp only [movingRaw,if_true]
    exact ringComm_same_block _ _ _
      (fun k => (moving_even_support b u p m l hd hm hgm true k).1)
      (fun k => (moving_even_support b u p l m hd hl hgl false k).2)
      ho i j hij
  · simp only [movingRaw,show (1 : Fin 2)≠0 by decide,if_false]
    exact ringComm_same_block _ _ _
      (fun k => (moving_even_support b u p l m hd hl hgl false k).1)
      (fun k => (moving_even_support b u p m l hd hm hgm true k).2)
      ho i j hij

section Graph
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem graph_raw_same_block (h s : Fin 2) (i j : Fin 8)
    (hij : i.val/4=j.val/4) :
    movingRaw (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) h s i j=zeroCoeff (DualNumber (L o)) := by
  let op := Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  exact moving_raw_same_block _ op.graph.physical _ _ _
    (Agent57GraphAxis.physical_graph_donor o) op.Qunit
    op.refL op.refR op.gramL op.gramR h s i j hij

theorem graph_reduced_same_block (h s : Fin 2) (i j : Fin 8)
    (hij : i.val/4=j.val/4) :
    movingReduced (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) h s i j=zeroCoeff (DualNumber (L o)) := by
  rw [movingReduced,graph_raw_same_block o h s i j hij]
  simp [reduceJet,CubicReduction.subtractMultiple,zeroCoeff]

/-- The mixed cubic obligation is automatically true on both
diagonal blocks. Only the genuinely odd entries remain. -/
theorem graph_degree_from_offblock_mixed
    (hm : ∀ s i j, i.val/4≠j.val/4 →
      let n := movingRaw (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      let q := movingCubic (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o)
      n.cdd*q.ccd=n.ccd*q.cdd) :
    ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0 := by
  apply Agent143DerivativeDescent.graph_degree_of_mixed o
    (Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹)
  intro s i j
  by_cases hij : i.val/4=j.val/4
  · dsimp only
    rw [graph_raw_same_block o 0 s i j hij]
    simp [zeroCoeff]
  · exact hm s i j hij

/-- Restrict the diagonal-jet raw obligation to the actual odd
support, by exact dual-ring vanishing on the complementary blocks. -/
theorem graph_diagonal_raw_from_offblock
    (hr : ∀ s i j, i.val/4≠j.val/4 →
      (CubicReduction.eval
        (movingRaw (physicalBase o) (rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o) 0 s i j)
        (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
        (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0) :
    ∀ s i j, (CubicReduction.eval
      (movingRaw (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0 := by
  intro s i j
  by_cases hij : i.val/4=j.val/4
  · rw [graph_raw_same_block o 0 s i j hij]
    simp [CubicReduction.eval,zeroCoeff]
  · exact hr s i j hij

/-- Every constant coefficient of the actual reduced dual numerator
vanishes once the original graph constant vector is zero.  The four
cubic coefficients follow from the already proved *field* degree
theorem, not from a dual-degree hypothesis. -/
theorem graph_reduced_constant_zero
    (hConst : ∀ g : Fin 2, ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0 g=0)
    (s : Fin 2) (i j : Fin 8) :
    CubicReduction.mapCoeff jetFst
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)=zeroCoeff (L o) := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let p := rulingRatio b
  let op : OpenChart b (diagonalInput b) l m :=
    Agent57GraphAxis.physical_graph_chart o 0 b.A⁻¹
  let n := movingReduced b p l m 0 s i j
  have hlow : n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧
      n.cd.fst=0 ∧ n.dd.fst=0 :=
    Agent104DerivativeClosure.graph_constant_coefficients b p l m op hConst s i j
  have hhigh : Five (CubicReduction.mapCoeff jetFst n) := by
    change Five (CubicReduction.mapCoeff jetFst (movingReduced b p l m 0 s i j))
    rw [movingReduced_fst b p l m 0 s i j 0 b.A⁻¹ op.Qunit]
    fin_cases s
    · simpa only [if_true] using
        left_five op (Agent52GraphPivot.graph_ccd_nonzero o) 0 i j
    · simpa only [show (1 : Fin 2)≠0 by decide,if_false] using
        right_five op (Agent52GraphPivot.graph_ccd_nonzero o) 0 i j
  change n.ccc.fst=0 ∧ n.ccd.fst=0 ∧ n.cdd.fst=0 ∧ n.ddd.fst=0 at hhigh
  change CubicReduction.mapCoeff jetFst n=zeroCoeff (L o)
  rcases hlow with ⟨hc,hd,hcc,hcd,hdd⟩
  rcases hhigh with ⟨hccc,hccd,hcdd,hddd⟩
  cases n
  simp_all [CubicReduction.mapCoeff,zeroCoeff,jetFst_apply]

/-- The entire reduced numerator, evaluated at any moving chart
coordinates, has zero constant part. No hypothesis about the
derivative of the moving cubic or raw diagonal is needed here. -/
theorem graph_reduced_eval_constant_zero
    (hConst : ∀ g : Fin 2, ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0 g=0)
    (s : Fin 2) (i j : Fin 8) (c d : DualNumber (L o)) :
    (CubicReduction.eval
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j) c d).fst=0 := by
  change jetFst (CubicReduction.eval _ c d)=0
  rw [CubicReduction.map_eval,graph_reduced_constant_zero o hConst s i j]
  simp [CubicReduction.eval,zeroCoeff]

end Graph
end
end Brent.Paper2.Nonlinear.Receiving.Agent155DerivativeRepair
