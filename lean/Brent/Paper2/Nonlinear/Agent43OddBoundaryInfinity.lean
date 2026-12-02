import Brent.Paper2.Nonlinear.Agent32OddInteriorPacking
import Brent.Paper2.Nonlinear.Agent29FinalOddRows
import Brent.Paper2.Nonlinear.Agent30OddRankPolynomial
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsCubic
import Brent.Paper2.Nonlinear.Agent30OddRankActual

/-! Bind the archived finite and infinity evaluation rows to the
physical seven-slot vector. In particular the entire 64-row infinity
block vanishes without a cross-vanishing premise. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent43OddBoundary
open scoped BigOperators
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open Agent32OddInterior
open CrossProjectorBinding (vec)
open CrossPolynomialOperator (block)
noncomputable section
set_option maxHeartbeats 0

def rowIndex (g ch : Fin 2) (e : Fin 16) : Fin 64 :=
  ⟨32*g.val+16*ch.val+e.val, by
    have hg := g.isLt
    have hc := ch.isLt
    have he := e.isLt
    omega⟩

theorem rowIndex_surj (i : Fin 64) :
    ∃ g ch : Fin 2, ∃ e : Fin 16, rowIndex g ch e=i := by
  refine ⟨Fin.ofNat 2 (i.val/32),Fin.ofNat 2 (i.val/16),
    Fin.ofNat 16 i.val,?_⟩
  apply Fin.ext
  have hi := i.isLt
  simp [rowIndex,Fin.val_ofNat] <;> omega

section Ring
variable {A : Type*} [CommRing A]

def weight (c d : A) (ch : Fin 2) (k : Fin 7) (leading : Bool) : A :=
  if leading && decide (k.val<5) then 0 else OddJetCoefficient.mon c d ch.val k

theorem eval_column (c d : A) (leading : Bool)
    (g ch g' ch' : Fin 2) (e e' : Fin 16) (k : Fin 7) :
    OddJetCoefficient.evalRow c d (rowIndex g ch e) (column g' ch' k e') leading =
      if g'=g ∧ ch'=ch ∧ e'=e then weight c d ch k leading else 0 := by
  have hg : (rowIndex g ch e).val/32=g.val := by
    have h1 := g.isLt
    have h2 := ch.isLt
    have h3 := e.isLt
    simp [rowIndex] <;> omega
  have hc : (rowIndex g ch e).val/16%2=ch.val := by
    have h1 := g.isLt
    have h2 := ch.isLt
    have h3 := e.isLt
    simp [rowIndex] <;> omega
  have he : (rowIndex g ch e).val%16=e.val := by
    have h1 := e.isLt
    simp [rowIndex] <;> omega
  have hg' : (column g' ch' k e').val/224=g'.val := by
    have h1 := g'.isLt
    have h2 := ch'.isLt
    have h3 := k.isLt
    have h4 := e'.isLt
    simp [column] <;> omega
  have hc' : (column g' ch' k e').val/112%2=ch'.val := by
    simpa [chartIndex,Fin.val_ofNat] using congrArg Fin.val (chart_column g' ch' k e')
  have he' : (column g' ch' k e').val%16=e'.val := by
    simpa [entry,Fin.val_ofNat] using congrArg Fin.val (entry_column g' ch' k e')
  have hk := mon_column g' ch' k e'
  change Fin.ofNat 7 ((column g' ch' k e').val/16)=k at hk
  simp only [OddJetCoefficient.evalRow,hg,hc,he,hg',hc',he',hk,weight]
  by_cases h1 : g'=g <;> by_cases h2 : ch'=ch <;> by_cases h3 : e'=e <;>
    simp_all [Fin.ext_iff,eq_comm]

/-- Exact contraction of an archived evaluation row, including its
grade, chart and row-major entry selection. The same result applies
to finite boundary rows and their dual-number lifts. -/
theorem eval_contraction (c d : A) (leading : Bool) (w : Fin 448 → A)
    (g ch : Fin 2) (e : Fin 16) :
    (∑ j : Fin 448,OddJetCoefficient.evalRow c d (rowIndex g ch e) j leading*w j)=
      ∑ k : Fin 7,weight c d ch k leading*w (column g ch k e) := by
  calc
    _ = ∑ x : Fin 2 × Fin 2 × Fin 7 × Fin 16,
          OddJetCoefficient.evalRow c d (rowIndex g ch e) (columnEquiv x) leading*
            w (columnEquiv x) :=
      (Equiv.sum_comp columnEquiv (fun j =>
        OddJetCoefficient.evalRow c d (rowIndex g ch e) j leading*w j)).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      change (∑ g' : Fin 2,∑ ch' : Fin 2,∑ k : Fin 7,∑ e' : Fin 16,
        OddJetCoefficient.evalRow c d (rowIndex g ch e) (column g' ch' k e') leading*
          w (column g' ch' k e'))=_
      have hinner (g' ch' : Fin 2) (k : Fin 7) :
          (∑ e' : Fin 16,OddJetCoefficient.evalRow c d (rowIndex g ch e)
            (column g' ch' k e') leading*w (column g' ch' k e'))=
          if g'=g ∧ ch'=ch then weight c d ch k leading*w (column g' ch' k e) else 0 := by
        simp_rw [eval_column]
        by_cases hg : g'=g <;> by_cases hc : ch'=ch <;>
          simp [hg,hc,ite_mul,Finset.sum_ite_eq']
      simp_rw [hinner]
      have hchart (g' : Fin 2) :
          (∑ ch' : Fin 2,∑ k : Fin 7,
            if g'=g ∧ ch'=ch then weight c d ch k leading*w (column g' ch' k e) else 0)=
          if g'=g then ∑ k : Fin 7,weight c d ch k leading*w (column g' ch k e) else 0 := by
        by_cases hg : g'=g
        · simp only [hg,true_and,if_true]
          rw [Finset.sum_comm]
          simp [Finset.sum_ite_eq']
        · simp [hg]
      simp_rw [hchart]
      simp [Finset.sum_ite_eq']

theorem eval_pack_contraction (c d : A) (leading : Bool)
    (B : Fin 2 → Fin 7 → Matrix (Fin 8) (Fin 8) A)
    (g ch : Fin 2) (e : Fin 16) :
    (∑ j : Fin 448,OddJetCoefficient.evalRow c d (rowIndex g ch e) j leading*pack B j)=
      vec (block (∑ k : Fin 7,weight c d ch k leading • B ch k) g) e := by
  rw [eval_contraction]
  simp [pack,vec,block,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

end Ring

section Physical
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The top part uses slots 5 and 6 only, with the exact common
c²d pivot removed in both charts. -/
theorem physical_top_entry {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (ch : Fin 2) (i j : Fin 8) (c d : K) :
    (∑ k : Fin 7,weight c d ch k true*oddMatrix b v l m ch k i j)=
      ActualOddInfinity.top
        (if ch=0 then oddLeft b v l m i j else oddRight b v l m i j) c d := by
  fin_cases ch
  · have h := left_support o hp i j
    simp [weight,oddMatrix,CubicReduction.vector,OddJetCoefficient.mon,
      ActualOddInfinity.top,Fin.sum_univ_succ,h.1,h.2] <;> ring
  · have h := right_support o hp i j
    simp [weight,oddMatrix,CubicReduction.vector,OddJetCoefficient.mon,
      ActualOddInfinity.top,Fin.sum_univ_succ,h.1,h.2] <;> ring

theorem actual_infinity_rows {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0) (i : Fin 64) :
    let s := EtaArchive.actualSource b
    ∑ j : Fin 448,OddJetCoefficient.evalRow (mixRight s l m 0)
      (-mixLeft s l m 0) i j true*actualVector b v l m j=0 := by
  dsimp only
  let c := mixRight (EtaArchive.actualSource b) l m 0
  let d := -mixLeft (EtaArchive.actualSource b) l m 0
  obtain ⟨g,ch,e,rfl⟩ := rowIndex_surj i
  change (∑ j : Fin 448,OddJetCoefficient.evalRow c d (rowIndex g ch e) j true*
    pack (oddMatrix b v l m) j)=0
  rw [eval_pack_contraction]
  have hmat : (∑ k : Fin 7,weight c d ch k true • oddMatrix b v l m ch k)=0 := by
    ext a t
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    rw [physical_top_entry o hp]
    have h := Agent29FinalOddRows.actual_infinity_both o a t
    fin_cases ch
    · simpa [oddLeft,oddOddCoeff,c,d] using h.1
    · simpa [oddRight,Worker10.rightOdd,c,d] using h.2
  rw [hmat]
  rfl

end Physical
end
end Brent.Paper2.Nonlinear.Receiving.Agent43OddBoundary

namespace Brent.Paper2.Nonlinear.Agent43OddBoundary
open Agent30OddRankSource Agent30OddRankActual Agent30OddRankPolynomial
open Receiving.Agent32OddInterior
open Receiving.Agent43OddBoundary (actual_infinity_rows)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

/-- Concrete generic infinity rows, without any remaining physical
or rank premise. The coefficients are the actual packed numerators. -/
theorem generic_infinity_rows (i : Fin 64) :
    ∑ j : Fin 448,OddJetCoefficient.evalRow aRight (-aLeft) i j true*
      actualVector base (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot j=0 := by
  exact actual_infinity_rows (Agent34PhysicalUnits.actual_openChart 0 0)
    Agent34PhysicalUnits.actual_ccd_nonzero i

/-- The infinity rows of the generic polynomial operator are constant
in the chart variables. Thus the actual zero row is stronger than the
divisibility by X₀ requested by physical_kernel. -/
theorem generic_infinity_divisibility (i : Fin 296)
    (hi : 168 ≤ i.val) (hj : i.val < 232) :
    polyEquation physical i ∣
      ∑ j : Fin 448,
        actualVector base (Agent34PhysicalUnits.orderedInput 0 0)
          firstRoot secondRoot j • polyRow physical i j := by
  have h104 : ¬ i.val < 104 := by omega
  have h168 : ¬ i.val < 168 := by omega
  let t : Fin 64 := Fin.ofNat 64 (i.val-168)
  have hrow (j : Fin 448) :
      polyRow physical i j =
        MvPolynomial.C (OddJetCoefficient.evalRow aRight (-aLeft) t j true) := by
    simp only [polyRow,row,h104,h168,hj,if_false,if_true,Data.map]
    rw [← map_neg,← OddJetCoefficient.map_evalRow]
    rfl
  have hzero : (∑ j : Fin 448,
        actualVector base (Agent34PhysicalUnits.orderedInput 0 0)
          firstRoot secondRoot j • polyRow physical i j)=0 := by
    simp only [hrow,MvPolynomial.smul_eq_C_mul,← map_mul,← map_sum]
    rw [show (∑ j : Fin 448,actualVector base
        (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot j *
        OddJetCoefficient.evalRow aRight (-aLeft) t j true)=0 by
      simpa only [mul_comm] using generic_infinity_rows t, map_zero]
  rw [hzero]
  exact dvd_zero _

end
end Brent.Paper2.Nonlinear.Agent43OddBoundary
