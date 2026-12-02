import Brent.Paper2.Nonlinear.Agent55OddScalarBinding
import Brent.Paper2.Nonlinear.Agent64OddPivotClosure

/-! Agent 32: replace the last quadratic ruling row by a tangent
functional at the undeformed receiving point. Unlike a single reduced
coordinate, the functional is independent of the mixed-cubic pivot.
The physical first-order identity is deliberately an explicit premise. -/
namespace Brent.Paper2.Nonlinear.Agent68ScalarClosure
open scoped BigOperators
open MvPolynomial Agent30OddRankPolynomial
open Agent30OddRankSource
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def qc {R : Type*} [CommRing R] (a : Data R) : R :=
  equation a 1 0 0

def qd {R : Type*} [CommRing R] (a : Data R) : R :=
  equation a 0 1 0

theorem qc_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Data R) : f (qc a)=qc (a.map f) := by
  simp [qc,equation_map]

theorem qd_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Data R) : f (qd a)=qd (a.map f) := by
  simp [qd,equation_map]

def weight {R : Type*} [CommRing R] (a : Data R) (k : Fin 448) : R :=
  (if k=0 then qd a else 0)-(if k=16 then qc a else 0)

theorem weight_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Data R) (k : Fin 448) :
    f (weight a k)=weight (a.map f) k := by
  simp [weight,apply_ite,qc_map,qd_map]

theorem witness_slopes :
    qc Agent30OddRankWitness.witness=906 ∧
    qd Agent30OddRankWitness.witness=257 := by decide

def P {R : Type*} [CommRing R] (a : Data R)
    (i k : Fin 448) : MvPolynomial (Fin 2) R :=
  if i.val<447 then polyRow a (Agent55OddRankAlternative.selectedRow i) k
  else C (weight a k)

def minor : OddRuling.M 448 :=
  OddRuling.cache (fun i k =>
    if i.val<447 then OddRuling.minor i k
    else weight Agent30OddRankWitness.witness k)

def leftInverse : OddRuling.M 448 := OddRuling.inv minor

/-- Replay the modified minor, not a characteristic-zero vanishing test. -/
theorem inverse_entries : ∀ i k : Fin 448,
    (leftInverse*minor) i k=(1 : OddRuling.M 448) i k := by decide

theorem minor_nonzero : minor.det≠0 := by
  intro hz
  have h := congrArg Matrix.det (Matrix.ext inverse_entries)
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  exact zero_ne_one h

theorem eval_P {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=Agent30OddRankWitness.witness)
    (i k : Fin 448) :
    eval (Agent55OddRankAlternative.point i) (MvPolynomial.map s (P a i k))=
      minor i k := by
  rw [minor,Agent30OddRankWitness.cache_eq]
  by_cases hi : i.val<447
  · simp only [P,Agent55OddRankAlternative.point,Agent55OddRankAlternative.coords,
      hi,if_true,eval_row,ha,Agent55OddRankAlternative.selectedRow]
    rw [Agent30OddRankWitness.witness_row,OddRulingCoefficient.witness_operator]
    rfl
  · simp [P,hi,weight_map,ha]

theorem tangent_sum {R L : Type*} [CommRing R] [Field L]
    (j : R →+* L) (a : Data R) (v : Fin 448 → L)
    (i : Fin 448) (hi : ¬i.val<447) :
    (∑ k : Fin 448,v k • MvPolynomial.map j (P a i k)) =
      C (v 0*qd (a.map j)-v 16*qc (a.map j)) := by
  simp only [P,hi,if_false,MvPolynomial.map_C,weight_map,
    MvPolynomial.smul_eq_C_mul,← map_mul]
  rw [← map_sum]
  congr 1
  simp [weight,mul_sub,mul_ite,Finset.sum_sub_distrib]

/-- Full generic rank from the original first 447 rows and the
first-order tangent equation. No pure quadratic ruling is required. -/
theorem kernel {R L : Type*} [CommRing R] [Field L]
    (s : R →+* OddRuling.F) (j : R →+* L) (hj : Function.Injective j)
    (a : Data R) (ha : a.map s=Agent30OddRankWitness.witness)
    (v : Fin 448 → L)
    (hrows : ∀ i : Fin 296, i.val<264 →
      MvPolynomial.map j (polyEquation a i) ∣
        ∑ k : Fin 448,v k • MvPolynomial.map j (polyRow a i k))
    (ht : v 0*qd (a.map j)=v 16*qc (a.map j)) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equations s j hj (P a)
    (Agent55OddRankAlternative.Q a)
    (Agent55OddRankAlternative.Q_nonzero s a ha) id
    Agent55OddRankAlternative.point (Agent55OddRankAlternative.eval_Q s a ha) _ v
  · intro w hw
    apply Closure.mulVec_zero_of_unit_det minor (Ne.isUnit minor_nonzero) w
    funext i
    have h := hw i
    change (∑ k : Fin 448,minor i k*w k)=0
    simpa only [id_eq,eval_P s a ha] using h
  · intro i
    by_cases hi : i.val<447
    · simpa only [P,Agent55OddRankAlternative.Q,hi,if_true] using
        hrows (Agent55OddRankAlternative.selectedRow i)
          (Agent55OddRankAlternative.selected_no_quadratic i hi)
    · rw [tangent_sum j a v i hi,ht,sub_self,map_zero]
      exact dvd_zero _

theorem physical_kernel (v : Fin 448 → K)
    (hrows : ∀ i : Fin 296, i.val<264 →
      polyEquation Agent30OddRankActual.physical i ∣
        ∑ k : Fin 448,v k • polyRow Agent30OddRankActual.physical i k)
    (ht : v 0*qd Agent30OddRankActual.physical=
      v 16*qc Agent30OddRankActual.physical) : v=0 := by
  obtain ⟨a,he,hm⟩ := Agent30OddRankActual.lift_data ()
  apply kernel (mark ()) (emb ()) (emb_inj ()) a hm v
  · intro i hi
    simp only [map_polyEquation,map_polyRow,he]
    exact hrows i hi
  · rw [he]
    exact ht

section Physical
open Receiving PhysicalSource
open Agent44OddClosure (vector vector_entry)
open Agent55OddRankAlternative (rawZero cubic coordinate_formula)

theorem physical_cubic_eval (c d : K) :
    equation Agent30OddRankActual.physical c d 0 =
      CubicReduction.eval cubic c d := by
  have h := Receiving.ActualGenericCrossRows.polyCubic_binding
    (Agent34PhysicalUnits.actual_openChart 0 0)
  have h' := congrArg (MvPolynomial.eval (![c,d] : Fin 2 → K)) h
  have hl : MvPolynomial.eval (![c,d] : Fin 2 → K)
      (CrossPolynomialOperator.polyCubic
        (CrossPolynomialOperator.physicalData base firstRoot secondRoot)) =
        equation Agent30OddRankActual.physical c d 0 := by
    simpa [equation,CrossPolynomialOperator.cubic,
      CrossPolynomialOperator.physicalData,Agent30OddRankActual.physical,
      Agent30OddRankActual.physicalRef] using
        (CrossPolynomialOperator.eval_polyCubic (RingHom.id K)
          (CrossPolynomialOperator.physicalData base firstRoot secondRoot) c d)
  rw [hl] at h'
  simpa [Receiving.ActualCrossQuotient.cubicPoly,CubicReduction.eval,
    CubicReduction.mapCoeff,cubic] using h'

theorem physical_slopes :
    qc Agent30OddRankActual.physical=cubic.c ∧
    qd Agent30OddRankActual.physical=cubic.d := by
  have hq := Agent64OddPivot.actual_chart_quadratics
  have h := Agent34PhysicalUnits.actual_openChart 0 0
  have hp := Receiving.ActualCubic.chart_pure_cubic h
  constructor
  · rw [qc,physical_cubic_eval]
    simp [CubicReduction.eval,cubic,hq.1,hp.1]
  · rw [qd,physical_cubic_eval]
    simp [CubicReduction.eval,cubic,hq.2,hp.2]

theorem coordinate_d_formula :
    vector 16=rawZero.d-(rawZero.ccd/cubic.ccd)*cubic.d := by
  have h := vector_entry 0 0 1 0
  change vector 16=(CubicReduction.reduce rawZero cubic).d at h
  exact h

/-- The first-order tangent functional is unchanged by subtracting
ANY multiple of the determinant cubic, even before dividing by its
mixed coefficient. -/
theorem tangent_subtract {R : Type*} [CommRing R]
    (n q : CubicReduction.Coeff R) (k : R) :
    (CubicReduction.subtractMultiple n q k).c*q.d -
      (CubicReduction.subtractMultiple n q k).d*q.c =
      n.c*q.d-n.d*q.c := by
  simp only [CubicReduction.subtractMultiple]
  ring

theorem physical_tangent_iff :
    vector 0*qd Agent30OddRankActual.physical =
      vector 16*qc Agent30OddRankActual.physical ↔
    rawZero.c*cubic.d=rawZero.d*cubic.c := by
  rw [physical_slopes.1,physical_slopes.2,coordinate_formula,coordinate_d_formula]
  constructor <;> intro h <;> linear_combination h

theorem marked_odd_of_tangent
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (hB : Agent44OddClosure.BoundaryClosure)
    (h3 : Agent44OddClosure.CubicRulingClosure)
    (ht : rawZero.c*cubic.d=rawZero.d*cubic.c) :
    Agent33MarkedDescentChart.OddZeros := by
  apply Agent44OddClosure.vector_is_marked.mpr
  apply physical_kernel vector _ (physical_tangent_iff.mpr ht)
  intro i hi
  by_cases h : i.val<104
  · exact Agent44OddClosure.interior_rows hx i h
  · by_cases hb : i.val<168
    · apply Agent30OddRankElimination.boundary_divisibility vector i (by omega) hb
      rw [← Agent44OddClosure.evalIndex_decode _,Agent44OddClosure.boundary_physical_binding]
      rw [hB _] <;> rfl
    · apply Agent30OddRankElimination.constant_divisibility vector i (by omega)
      by_cases hin : i.val<232
      · exact Agent44OddClosure.infinity_rows i (by omega) hin
      · have h104 : ¬i.val<104 := by omega
        have h168 : ¬i.val<168 := by omega
        simp only [row,if_neg h104,if_neg h168,if_neg hin,if_pos hi]
        rw [Agent44OddClosure.cubic_row_exact,h3 _] <;> rfl

end Physical
end
end Brent.Paper2.Nonlinear.Agent68ScalarClosure
