import Brent.Paper2.Nonlinear.Agent44OddClosureInterior

/-! Exact contraction of every finite and infinity evaluation row
against the marked coefficient vector. In particular the physical
infinity identities supply the 64 generic infinity rows. -/
namespace Brent.Paper2.Nonlinear.Agent44OddClosure
open scoped BigOperators
open Receiving PhysicalSource
open Receiving.Agent32OddInterior (column columnEquiv)
open Receiving.Agent29FinalRemainder (coefficient reduced packed_column)
open Receiving.Agent28OddJetCoefficients (physIndex)
open Receiving.ActualOddInfinity
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (physical aLeft aRight)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

def evalIndex (g ch : Fin 2) (e : Fin 16) : Fin 64 :=
  ⟨32*g.val+16*ch.val+e.val,by
    have hg := g.isLt
    have hc := ch.isLt
    have he := e.isLt
    omega⟩

theorem evalIndex_decode (i : Fin 64) :
    evalIndex (Fin.ofNat 2 (i.val/32)) (Fin.ofNat 2 (i.val/16))
      (Fin.ofNat 16 i.val)=i := by
  apply Fin.ext
  have hi := i.isLt
  simp [evalIndex,Fin.val_ofNat] <;> omega

def selectedMon {L : Type*} [CommRing L] (c d : L)
    (ch : Fin 2) (k : Fin 7) (leading : Bool) : L :=
  if leading && decide (k.val<5) then 0 else OddJetCoefficient.mon c d ch.val k

theorem eval_column {L : Type*} [CommRing L] (c d : L)
    (g ch a b : Fin 2) (e f : Fin 16) (k : Fin 7) (leading : Bool) :
    OddJetCoefficient.evalRow c d (evalIndex g ch e) (column a b k f) leading=
      if a=g ∧ b=ch ∧ f=e then selectedMon c d b k leading else 0 := by
  have hg := g.isLt
  have hc := ch.isLt
  have ha := a.isLt
  have hb := b.isLt
  have he := e.isLt
  have hf := f.isLt
  have hk := k.isLt
  have r0 : (evalIndex g ch e).val/32=g.val := by
    simp [evalIndex] <;> omega
  have r1 : (evalIndex g ch e).val/16%2=ch.val := by
    simp [evalIndex] <;> omega
  have r2 : (evalIndex g ch e).val%16=e.val := by
    simp [evalIndex] <;> omega
  have c0 : (column a b k f).val/224=a.val := by
    simp [column] <;> omega
  have c1 : (column a b k f).val/112%2=b.val := by
    simp [column] <;> omega
  have c2 : (column a b k f).val%16=f.val := by
    simp [column] <;> omega
  have c3 : Fin.ofNat 7 ((column a b k f).val/16)=k :=
    Receiving.Agent32OddInterior.mon_column a b k f
  simp only [OddJetCoefficient.evalRow,r0,r1,r2,c0,c1,c2,c3,selectedMon]
  have h : (g.val=a.val ∧ ch.val=b.val ∧ e.val=f.val) ↔
      (a=g ∧ b=ch ∧ f=e) := by
    constructor
    · rintro ⟨h0,h1,h2⟩
      exact ⟨Fin.ext h0.symm,Fin.ext h1.symm,Fin.ext h2.symm⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
  -- Rewrite the proposition itself; no dependent branch congruence
  -- proof is required for this ordinary scalar if-expression.
  simp only [h]

/-- The actual archived evaluation row sums exactly seven entries
from one chart and parity block, or the two cubic entries at infinity. -/
theorem eval_contraction {L : Type*} [CommRing L] (w : Fin 448 → L)
    (c d : L) (g ch : Fin 2) (e : Fin 16) (leading : Bool) :
    (∑ j : Fin 448,w j*OddJetCoefficient.evalRow c d (evalIndex g ch e) j leading)=
      ∑ k : Fin 7,w (column g ch k e)*selectedMon c d ch k leading := by
  calc
    _ = ∑ x : Fin 2 × Fin 2 × Fin 7 × Fin 16,
          w (columnEquiv x)*OddJetCoefficient.evalRow c d
            (evalIndex g ch e) (columnEquiv x) leading :=
      (Equiv.sum_comp columnEquiv (fun j => w j*OddJetCoefficient.evalRow c d
        (evalIndex g ch e) j leading)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      change (∑ a : Fin 2,∑ b : Fin 2,∑ k : Fin 7,∑ f : Fin 16,
        w (column a b k f)*OddJetCoefficient.evalRow c d
          (evalIndex g ch e) (column a b k f) leading)=_
      simp_rw [eval_column]
      rw [Finset.sum_eq_single g]
      · rw [Finset.sum_eq_single ch]
        · apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_eq_single e]
          · simp
          · intro f _ hf
            simp [hf]
          · simp
        · intro b _ hb
          simp [hb]
        · simp
      · intro a _ ha
        simp [ha]
      · simp

theorem vector_entry (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    vector (column g ch k e)=
      coefficient base (Agent34PhysicalUnits.orderedInput 0 0)
        firstRoot secondRoot ch k
        (physIndex g (Fin.ofNat 4 (e.val/4))) (physIndex g (Fin.ofNat 4 e.val)) := by
  have he : column g ch k e=Receiving.Agent28OddJetCoefficients.column g ch k
      (Fin.ofNat 4 (e.val/4)) (Fin.ofNat 4 e.val) := by
    apply Fin.ext
    have ht := e.isLt
    simp [column,Receiving.Agent28OddJetCoefficients.column,Fin.val_ofNat] <;> omega
  rw [he]
  exact packed_column _ _ _ _ _ _ _ _ _

/-- The two physical infinity numerator identities bind to the same
seven coefficients that occur in the generic interior rank theorem. -/
theorem infinity_entry (g ch : Fin 2) (e : Fin 16) :
    (∑ k : Fin 7,vector (column g ch k e)*selectedMon aRight (-aLeft) ch k true)=0 := by
  let v := Agent34PhysicalUnits.orderedInput 0 0
  let i := physIndex g (Fin.ofNat 4 (e.val/4))
  let j := physIndex g (Fin.ofNat 4 e.val)
  let n := reduced base v firstRoot secondRoot ch i j
  have hp : n.ccd=0 := CubicReduction.leading_zero _ _
    Agent34PhysicalUnits.actual_ccd_nonzero
  have ht := Receiving.Agent29FinalOddRows.actual_infinity_both
    (Agent34PhysicalUnits.actual_openChart 0 0) i j
  simp_rw [vector_entry]
  change (∑ k : Fin 7,CubicReduction.vector n ch.val k*
    selectedMon aRight (-aLeft) ch k true)=0
  fin_cases ch
  · have ho : n.ddd=0 :=
      Receiving.Agent29FinalRemainder.left_pure (Agent34PhysicalUnits.actual_openChart 0 0) i j
    have hz : top n aRight (-aLeft)=0 := ht.1
    rw [left_top_row n _ _ hp ho] at hz
    simp [selectedMon,OddJetCoefficient.mon,CubicReduction.vector,Fin.sum_univ_succ]
    <;> linear_combination hz
  · have ho : n.ccc=0 :=
      Receiving.Agent29FinalRemainder.right_pure (Agent34PhysicalUnits.actual_openChart 0 0) i j
    have hz : top n aRight (-aLeft)=0 := ht.2
    rw [right_top_row n _ _ hp ho] at hz
    simp [selectedMon,OddJetCoefficient.mon,CubicReduction.vector,Fin.sum_univ_succ]
    <;> linear_combination hz

theorem infinity_eval (i : Fin 64) :
    (∑ j : Fin 448,vector j*OddJetCoefficient.evalRow aRight (-aLeft) i j true)=0 := by
  rw [← evalIndex_decode i,eval_contraction]
  exact infinity_entry _ _ _

/-- All 64 infinity equations in the actual generic operator;
the determinant/rank argument can now consume these without an
extra infinity-row premise. -/
theorem infinity_rows (i : Fin 296) (hi : 168≤i.val) (hj : i.val<232) :
    (∑ j : Fin 448,vector j*Agent30OddRankPolynomial.row physical 0 0 i j)=0 := by
  have hn : ¬i.val<104 := by omega
  have hb : ¬i.val<168 := by omega
  simp only [Agent30OddRankPolynomial.row,if_neg hn,if_neg hb,if_pos hj]
  exact infinity_eval (Fin.ofNat 64 (i.val-168))

theorem infinity_divisibility (i : Fin 296) (hi : 168≤i.val) (hj : i.val<232) :
    Agent30OddRankPolynomial.polyEquation physical i ∣
      ∑ j : Fin 448,vector j • Agent30OddRankPolynomial.polyRow physical i j :=
  Agent30OddRankElimination.constant_divisibility vector i hi (infinity_rows i hi hj)

end
end Brent.Paper2.Nonlinear.Agent44OddClosure
