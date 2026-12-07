import Brent.Paper2.Nonlinear.ReducedOddRankMinor
import Brent.Paper2.Nonlinear.ReducedOddCertificate
import Brent.Paper2.Residual.GaussianInverseCorrectness
import Brent.Paper2.Nonlinear.SingleOdd
import Brent.Paper2.Nonlinear.OddClosureBoundary
import Brent.Paper2.Nonlinear.OddRankAlternative

/-! development contributor: a genuinely left-supported 224-column odd operator.
The column order is parity, chart, monomial, row-major entry.
The residue left-only operator has rank 220; four explicit left
coordinates complete a square minor. No residue upper rank bound is
used in characteristic zero. The four coordinates remain obligations.
Neither right boundary nor either ruling closure is required here. -/
namespace Brent.Paper2.Nonlinear.ReducedOddRank
open scoped BigOperators
open MvPolynomial OddRankPolynomial
open OddRankSource
open OddRankActual (physical)
open OddClosure (vector)
open Receiving
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def project {L : Type*} (v : Fin 448 → L) : Fin 224 → L :=
  fun k => v (leftIndex k)

theorem right_chart (k : Fin 224) : (rightIndex k).val/112%2=1 := by
  have hk := k.isLt
  change (224*(k.val/112)+112+k.val%112)/112%2=1
  omega

theorem left_chart (k : Fin 224) : (leftIndex k).val/112%2=0 := by
  have hk := k.isLt
  change (224*(k.val/112)+112*0+k.val%112)/112%2=0
  omega

theorem leftIndex_column (g : Fin 2) (k : Fin 7) (i j : Fin 4) :
    leftIndex (⟨112*g.val+16*k.val+4*i.val+j.val,by
      have hg := g.isLt
      have hk := k.isLt
      have hi := i.isLt
      have hj := j.isLt
      omega⟩ : Fin 224)=Receiving.OddJetCoefficients.column g 0 k i j := by
  apply Fin.ext
  have hg := g.isLt
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  simp [leftIndex,chartEquiv,Receiving.OddJetCoefficients.column] <;> omega

/-- Exactly the required physical rows, in the real packed order. -/
theorem leftRows_of_project_zero (h : project vector=0) :
    SingleOdd.LeftOddRows := by
  intro g k i j
  let t : Fin 224 := ⟨112*g.val+16*k.val+4*i.val+j.val,by
    have hg := g.isLt
    have hk := k.isLt
    have hi := i.isLt
    have hj := j.isLt
    omega⟩
  have hz := congrFun h t
  change vector (leftIndex t)=0 at hz
  rw [show leftIndex t=Receiving.OddJetCoefficients.column g 0 k i j
    from leftIndex_column g k i j] at hz
  exact hz

/-- Only centralizer and trace rows of the left chart and evaluations
of that chart are retained. Swap rows are NOT left-supported. -/
def LeftRow (i : Fin 296) : Prop :=
  (i.val<96 ∧ i.val/16%3=1) ∨
  (96≤i.val ∧ i.val<100) ∨
  (104≤i.val ∧ i.val<168 ∧ (i.val-104)/16%2=0) ∨
  (168≤i.val ∧ i.val<232 ∧ (i.val-168)/16%2=0)

instance (i : Fin 296) : Decidable (LeftRow i) := by
  unfold LeftRow
  infer_instance

/-- Structural zero nuisance block over EVERY coefficient ring. -/
theorem row_right_zero {L : Type*} [CommRing L]
    (a : Data L) (c d : L) (i : Fin 296) (hi : LeftRow i)
    (j : Fin 448) (hj : j.val/112%2=1) : row a c d i j=0 := by
  rcases hi with h | h | h | h
  · have h104 : i.val<104 := by omega
    have hv : (Fin.ofNat 104 i.val).val=i.val := by
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt h104]
    simp [row,h104,OddRulingCoefficient.pointRow,hv,h.1,h.2,hj]
  · have h104 : i.val<104 := by omega
    have hv : (Fin.ofNat 104 i.val).val=i.val := by
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt h104]
    have hn : ¬i.val<96 := by omega
    have hc : (i.val-96)/4=0 := by omega
    simp [row,h104,OddRulingCoefficient.pointRow,hv,hn,hc,hj]
  · have hn : ¬i.val<104 := by omega
    have ht : i.val-104<64 := by omega
    have hv : (Fin.ofNat 64 (i.val-104)).val=i.val-104 := by
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt ht]
    simp [row,hn,h.2.1,OddJetCoefficient.evalRow,hv,h.2.2,hj]
  · have hn : ¬i.val<104 := by omega
    have hb : ¬i.val<168 := by omega
    have ht : i.val-168<64 := by omega
    have hv : (Fin.ofNat 64 (i.val-168)).val=i.val-168 := by
      simp [Fin.val_ofNat,Nat.mod_eq_of_lt ht]
    simp [row,hn,hb,h.2.1,OddJetCoefficient.evalRow,hv,h.2.2,hj]

theorem poly_right_zero {L : Type*} [CommRing L] (a : Data L)
    (i : Fin 296) (hi : LeftRow i) (k : Fin 224) :
    polyRow a i (rightIndex k)=0 :=
  row_right_zero (a.map C) (X 0) (X 1) i hi _ (right_chart k)

theorem project_sum {L : Type*} [CommRing L] (a : Data L)
    (v : Fin 448 → L) (i : Fin 296) (hi : LeftRow i) :
    (∑ j : Fin 448,v j • polyRow a i j)=
      ∑ k : Fin 224,project v k • polyRow a i (leftIndex k) := by
  classical
  calc
    _ = ∑ x : Fin 2 × Fin 224,
      v (chartEquiv x) • polyRow a i (chartEquiv x) :=
      (Equiv.sum_comp chartEquiv (fun j => v j • polyRow a i j)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type,Fin.sum_univ_two]
      change (∑ k : Fin 224,project v k • polyRow a i (leftIndex k))+
        (∑ k : Fin 224,v (rightIndex k) • polyRow a i (rightIndex k))=_
      simp [poly_right_zero a i hi]

def rowIndex (i : Fin 224) : Fin 296 :=
  OddRankWitness.rowIndex (sel i)
theorem selected_left : ∀ i : Fin 224, i.val<220 → LeftRow (rowIndex i) := by decide +kernel

def P {R : Type*} [CommRing R] (a : Data R)
    (i k : Fin 224) : MvPolynomial (Fin 2) R :=
  if i.val<220 then polyRow a (rowIndex i) (leftIndex k)
  else if k=extraIndex i then 1 else 0

def Q {R : Type*} [CommRing R] (a : Data R) (i : Fin 224) : MvPolynomial (Fin 2) R :=
  if i.val<220 then polyEquation a (rowIndex i) else X 0

def point (i : Fin 224) : Fin 2 → OddRuling.F :=
  if i.val<220 then OddRankWitness.point (sel i) else ![0,0]

/-- The original Gaussian inverse is a left inverse. The elimination is not
run in the kernel: its correctness theorem is applied to the kernel-checked
left inverse of `ReducedOddCertificate`. -/
theorem inverse_entries : ∀ i k : Fin 224,
    (leftInverse*minor) i k=(1 : OddRuling.M 224) i k := by
  intro i k
  have hB : Witness.leftInverse*minor=1 := by
    rw [Witness.minor_eq_table]
    exact Witness.left_inverse_mul
  have h := Residual.GaussianEliminationStages.inverse_mul_of_left_inverse minor _ hB
  exact congrFun (congrFun h i) k

theorem minor_nonzero : minor.det≠0 := by
  intro hz
  have h := congrArg Matrix.det (Matrix.ext inverse_entries)
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at h
  exact zero_ne_one h

theorem eval_P {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (i k : Fin 224) : eval (point i) (MvPolynomial.map s (P a i k))=minor i k := by
  rw [minor,OddRankWitness.cache_eq]
  by_cases hi : i.val<220
  · simp only [P,point,hi,if_true,OddRankWitness.point,eval_row,ha,rowIndex]
    rw [OddRankWitness.witness_row,OddRulingCoefficient.witness_operator]
    rfl
  · simp [P,point,hi]

theorem Q_nonzero {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (i : Fin 224) : MvPolynomial.map s (Q a i)≠0 := by
  by_cases hi : i.val<220
  · simpa [Q,hi] using OddRankWitness.equation_nonzero s a ha (rowIndex i)
  · simp [Q,hi]

theorem eval_Q {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (i : Fin 224) : eval (point i) (MvPolynomial.map s (Q a i))=0 := by
  by_cases hi : i.val<220
  · simp only [Q,point,hi,if_true,OddRankWitness.point,eval_equation,ha,rowIndex]
    exact OddRankWitness.witness_equation (sel i)
  · simp [Q,point,hi]

/-- Full-column rank transfers on the RESTRICTED operator, not on a
quotient by a nuisance block whose rank might increase. -/
theorem kernel {R L : Type*} [CommRing R] [Field L]
    (s : R →+* OddRuling.F) (j : R →+* L) (hj : Function.Injective j)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (v : Fin 224 → L)
    (hrows : ∀ i : Fin 296, LeftRow i →
      MvPolynomial.map j (polyEquation a i) ∣
        ∑ k : Fin 224,v k • MvPolynomial.map j (polyRow a i (leftIndex k)))
    (hcoord : ∀ i : Fin 4,v (extra i)=0) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equations s j hj (P a) (Q a)
    (Q_nonzero s a ha) id point (eval_Q s a ha) _ v
  · intro w hw
    apply Closure.mulVec_zero_of_unit_det minor (Ne.isUnit minor_nonzero) w
    funext i
    have h := hw i
    change (∑ k : Fin 224,minor i k*w k)=0
    simpa only [id_eq,eval_P s a ha] using h
  · intro i
    by_cases hi : i.val<220
    · simpa only [P,Q,hi,if_true] using hrows (rowIndex i) (selected_left i hi)
    · have hz : (∑ k : Fin 224,v k • MvPolynomial.map j (P a i k))=0 := by
        simp only [P,hi,if_false]
        rw [Finset.sum_eq_single (extraIndex i)]
        · simp [extraIndex,hcoord]
        · intro k _ hk
          simp [hk]
        · simp
      rw [hz]
      exact dvd_zero _

/-- Actual characteristic-zero projected kernel theorem. No equation
or zero assumption on the 224 right-chart nuisance coordinates. -/
theorem physical_project_kernel (v : Fin 448 → K)
    (hrows : ∀ i : Fin 296, LeftRow i →
      polyEquation physical i ∣ ∑ k : Fin 448,v k • polyRow physical i k)
    (hcoord : ∀ i : Fin 4,project v (extra i)=0) : project v=0 := by
  obtain ⟨a,he,hm⟩ := OddRankActual.lift_data ()
  apply kernel (mark ()) (emb ()) (emb_inj ()) a hm (project v) _ hcoord
  intro i hi
  simp only [map_polyEquation,map_polyRow,he]
  rw [← project_sum physical v i hi]
  exact hrows i hi

def LeftBoundaryRows : Prop :=
  ∀ i : Fin 64, i.val/16%2=0 →
    AdjoinRoot.mk OddRankBoundary.genericQuadratic
      (OddRankElimination.boundaryNumerator vector i)=0

def FourCoordinates : Prop := ∀ i : Fin 4,project vector (extra i)=0

/-- One-chart finite boundary, all left interior rows (currently
supplied by both cross families), and four left coefficients suffice.
The 64 infinity equations already have an unconditional binding. -/
theorem marked_left_of_four
    (hx : MarkedDescentChart.CrossZeros)
    (hb : LeftBoundaryRows) (hc : FourCoordinates) :
    SingleOdd.LeftOddRows := by
  apply leftRows_of_project_zero
  apply physical_project_kernel vector _ hc
  intro i hi
  by_cases hI : i.val<104
  · exact OddClosure.interior_rows hx i hI
  · by_cases hB : i.val<168
    · have ht : i.val-104<64 := by omega
      have hch : (Fin.ofNat 64 (i.val-104)).val/16%2=0 := by
        rcases hi with h | h | h | h
        · omega
        · omega
        · simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ht] using h.2.2
        · omega
      exact OddRankElimination.boundary_divisibility vector i
        (by omega) hB (hb _ hch)
    · have hin : i.val<232 := by rcases hi with h | h | h | h <;> omega
      exact OddClosure.infinity_divisibility i (by omega) hin

theorem dimension_rank_of_four
    (ha : FinalTheoremIdentities.OneAxes)
    (hx : MarkedDescentChart.CrossZeros)
    (hb : LeftBoundaryRows) (hc : FourCoordinates) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  SingleOdd.dimension_rank_of_one_axes_left_odd ha (marked_left_of_four hx hb hc)

end
end Brent.Paper2.Nonlinear.ReducedOddRank
