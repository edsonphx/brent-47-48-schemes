import Brent.Paper2.Nonlinear.Agent76FinalClosureLeftFour
import Brent.Paper2.Nonlinear.Agent64OddPivotClosure

/-! Agent 55: pure-quadratic augmentation of the left-supported rank
certificate. Independent elimination mod 1013 gives rank 220 and free
columns 175,191,222,223. The four new coordinate functionals restricted
to that normalized kernel have determinant 409 mod 1013.
The actual square inverse below transfers full rank, not upper rank.
Pure quadratic coefficients have no cubic-pivot correction. Their
physical vanishing is not asserted here. -/
namespace Brent.Paper2.Nonlinear.Agent91LeftSymmetry
open scoped BigOperators
open MvPolynomial Agent30OddRankPolynomial Agent67ReducedOddRank
open Agent30OddRankSource
open Agent30OddRankActual (physical)
open Agent44OddClosure (vector)
open Receiving
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def quadExtra : Fin 4 → Fin 224 := ![32,144,64,176]
def quadExtraIndex (i : Fin 224) : Fin 224 :=
  quadExtra (Fin.ofNat 4 (i.val-220))

def Pquad {R : Type*} [CommRing R] (a : Data R)
    (i k : Fin 224) : MvPolynomial (Fin 2) R :=
  if i.val<220 then polyRow a (rowIndex i) (leftIndex k)
  else if k=quadExtraIndex i then 1 else 0

def quadMinor : OddRuling.M 224 := OddRuling.cache (fun i k =>
  if i.val<220 then OddRuling.operator (sel i) (leftIndex k)
  else if k=quadExtraIndex i then 1 else 0)

def quadInverse : OddRuling.M 224 := OddRuling.inv quadMinor

theorem quad_inverse_entries : ∀ i k : Fin 224,
    (quadInverse*quadMinor) i k=(1 : OddRuling.M 224) i k := by decide

theorem quad_minor_nonzero : quadMinor.det≠0 := by
  intro hz
  have h := congrArg Matrix.det (Matrix.ext quad_inverse_entries)
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  exact zero_ne_one h

theorem eval_Pquad {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=Agent30OddRankWitness.witness)
    (i k : Fin 224) : eval (point i) (MvPolynomial.map s (Pquad a i k))=quadMinor i k := by
  rw [quadMinor,Agent30OddRankWitness.cache_eq]
  by_cases hi : i.val<220
  · simp only [Pquad,point,hi,if_true,Agent30OddRankWitness.point,eval_row,ha,rowIndex]
    rw [Agent30OddRankWitness.witness_row,OddRulingCoefficient.witness_operator]
    rfl
  · simp [Pquad,point,hi]

/-- Full-column rank transfers on the RESTRICTED operator, not on a
quotient by a nuisance block whose rank might increase. -/
theorem quad_kernel {R L : Type*} [CommRing R] [Field L]
    (s : R →+* OddRuling.F) (j : R →+* L) (hj : Function.Injective j)
    (a : Data R) (ha : a.map s=Agent30OddRankWitness.witness)
    (v : Fin 224 → L)
    (hrows : ∀ i : Fin 296, LeftRow i →
      MvPolynomial.map j (polyEquation a i) ∣
        ∑ k : Fin 224,v k • MvPolynomial.map j (polyRow a i (leftIndex k)))
    (hcoord : ∀ i : Fin 4,v (quadExtra i)=0) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equations s j hj (Pquad a) (Q a)
    (Q_nonzero s a ha) id point (eval_Q s a ha) _ v
  · intro w hw
    apply Closure.mulVec_zero_of_unit_det quadMinor (Ne.isUnit quad_minor_nonzero) w
    funext i
    have h := hw i
    change (∑ k : Fin 224,quadMinor i k*w k)=0
    simpa only [id_eq,eval_Pquad s a ha] using h
  · intro i
    by_cases hi : i.val<220
    · simpa only [Pquad,Q,hi,if_true] using hrows (rowIndex i) (selected_left i hi)
    · have hz : (∑ k : Fin 224,v k • MvPolynomial.map j (Pquad a i k))=0 := by
        simp only [Pquad,hi,if_false]
        rw [Finset.sum_eq_single (quadExtraIndex i)]
        · simp [quadExtraIndex,hcoord]
        · intro k _ hk
          simp [hk]
        · simp
      rw [hz]
      exact dvd_zero _

/-- Actual characteristic-zero projected quad_kernel theorem. No equation
or zero assumption on the 224 right-chart nuisance coordinates. -/
theorem physical_quad_kernel (v : Fin 448 → K)
    (hrows : ∀ i : Fin 296, LeftRow i →
      polyEquation physical i ∣ ∑ k : Fin 448,v k • polyRow physical i k)
    (hcoord : ∀ i : Fin 4,project v (quadExtra i)=0) : project v=0 := by
  obtain ⟨a,he,hm⟩ := Agent30OddRankActual.lift_data ()
  apply quad_kernel (mark ()) (emb ()) (emb_inj ()) a hm (project v) _ hcoord
  intro i hi
  simp only [map_polyEquation,map_polyRow,he]
  rw [← project_sum physical v i hi]
  exact hrows i hi


open Agent76FinalClosure (leftCoeff)

theorem quad0_binding : project vector (quadExtra 0)=leftCoeff 2 0 0 := by
  change vector (Agent32OddInterior.column 0 0 2 0)=_
  exact Agent44OddClosure.vector_entry 0 0 2 0

theorem quad1_binding : project vector (quadExtra 1)=leftCoeff 2 4 4 := by
  change vector (Agent32OddInterior.column 1 0 2 0)=_
  exact Agent44OddClosure.vector_entry 1 0 2 0

theorem quad2_binding : project vector (quadExtra 2)=leftCoeff 4 0 0 := by
  change vector (Agent32OddInterior.column 0 0 4 0)=_
  exact Agent44OddClosure.vector_entry 0 0 4 0

theorem quad3_binding : project vector (quadExtra 3)=leftCoeff 4 4 4 := by
  change vector (Agent32OddInterior.column 1 0 4 0)=_
  exact Agent44OddClosure.vector_entry 1 0 4 0

def PurePhysical : Prop :=
  leftCoeff 2 0 0=0 ∧ leftCoeff 2 4 4=0 ∧
  leftCoeff 4 0 0=0 ∧ leftCoeff 4 4 4=0

def raw (i j : Fin 8) : CubicReduction.Coeff K :=
  Agent29FinalRemainder.unreduced base
    (Agent34PhysicalUnits.orderedInput 0 0) firstRoot secondRoot 0 i j

theorem cc_raw (i j : Fin 8) : leftCoeff 2 i j=(raw i j).cc := by
  change (CubicReduction.reduce (raw i j)
    (ActualCubic.chartCoeff base firstRoot secondRoot)).cc=_
  simp [CubicReduction.reduce,CubicReduction.subtractMultiple,
    Agent64OddPivot.actual_chart_quadratics.1]

theorem dd_raw (i j : Fin 8) : leftCoeff 4 i j=(raw i j).dd := by
  change (CubicReduction.reduce (raw i j)
    (ActualCubic.chartCoeff base firstRoot secondRoot)).dd=_
  simp [CubicReduction.reduce,CubicReduction.subtractMultiple,
    Agent64OddPivot.actual_chart_quadratics.2]

theorem pure_iff_raw : PurePhysical ↔
    (raw 0 0).cc=0 ∧ (raw 4 4).cc=0 ∧
    (raw 0 0).dd=0 ∧ (raw 4 4).dd=0 := by
  simp only [PurePhysical,cc_raw,dd_raw]

theorem pure_coordinates (h : PurePhysical) :
    ∀ i : Fin 4,project vector (quadExtra i)=0 := by
  intro i
  fin_cases i
  · exact quad0_binding.trans h.1
  · exact quad1_binding.trans h.2.1
  · exact quad2_binding.trans h.2.2.1
  · exact quad3_binding.trans h.2.2.2

theorem marked_left_of_pure
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (hb : LeftBoundaryRows) (hc : PurePhysical) :
    Agent48SingleOdd.LeftOddRows := by
  apply leftRows_of_project_zero
  apply physical_quad_kernel vector _ (pure_coordinates hc)
  intro i hi
  by_cases hI : i.val<104
  · exact Agent44OddClosure.interior_rows hx i hI
  · by_cases hB : i.val<168
    · have ht : i.val-104<64 := by omega
      have hch : (Fin.ofNat 64 (i.val-104)).val/16%2=0 := by
        rcases hi with h | h | h | h
        · omega
        · omega
        · simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ht] using h.2.2
        · omega
      exact Agent30OddRankElimination.boundary_divisibility vector i
        (by omega) hB (hb _ hch)
    · have hin : i.val<232 := by rcases hi with h | h | h | h <;> omega
      exact Agent44OddClosure.infinity_divisibility i (by omega) hin


theorem dimension_rank_of_cross_pure
    (hx : Agent33MarkedDescentChart.CrossZeros) (h : PurePhysical) :
    ringKrullDim Residual.DPS48LocalRing=151 ∧ Residual.actualJacobian.rank=2153 := by
  have hb : LeftBoundaryRows := fun i _ =>
    Agent61BoundaryClosure.boundary_rows_of_left hx.1 i
  exact Agent66Completion.dimension_rank_of_single_axis_left_rows
    (Agent76FinalClosure.singleAxis_of_cross hx) (marked_left_of_pure hx hb h)

end
end Brent.Paper2.Nonlinear.Agent91LeftSymmetry
