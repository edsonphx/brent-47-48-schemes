import Brent.Paper2.Nonlinear.OddRankActual
import Brent.Paper2.Nonlinear.OddRankElimination
import Brent.Paper2.Nonlinear.OddRulingAlternativeCertificate
import Brent.Paper2.Residual.GaussianInverseCorrectness

/-! Independent alternative to the final quadratic ruling row.

Exact modular replay of the archived odd operator shows rank 447
before the quadratic ruling rows. The first 447 selected rows
are unchanged; the remaining coordinate functional can instead be
the first linear coefficient (column 0). This certificate therefore
reduces the outstanding quadratic ruling issue to one scalar
physical coefficient identity. No generic vanishing follows from
the modular replay alone. -/
namespace Brent.Paper2.Nonlinear.OddRankAlternative
open scoped BigOperators
open MvPolynomial OddRankPolynomial
open OddRankSource
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def selectedRow (i : Fin 448) : Fin 296 :=
  OddRankWitness.rowIndex (OddRuling.selected i)

theorem selected_no_quadratic :
    ∀ i : Fin 448, i.val < 447 → (selectedRow i).val < 264 := by decide +kernel

def P {R : Type*} [CommRing R] (a : Data R)
    (i j : Fin 448) : MvPolynomial (Fin 2) R :=
  if i.val < 447 then polyRow a (selectedRow i) j
  else if j=0 then 1 else 0

def Q {R : Type*} [CommRing R] (a : Data R)
    (i : Fin 448) : MvPolynomial (Fin 2) R :=
  if i.val < 447 then polyEquation a (selectedRow i) else X 0

def coords (i : Fin 448) : OddRuling.F × OddRuling.F :=
  if i.val < 447 then OddRankWitness.coordinates (OddRuling.selected i)
  else (0,0)

def point (i : Fin 448) : Fin 2 → OddRuling.F :=
  ![(coords i).1,(coords i).2]

def minor : OddRuling.M 448 :=
  OddRuling.cache (fun i j =>
    if i.val < 447 then OddRuling.minor i j
    else if j=0 then 1 else 0)

/-- The minor is `OddRuling.alternativeMinor`, whose left inverse is
checked in the kernel by `OddRulingAlternativeCertificate`. -/
theorem minor_eq_alternative : minor=OddRuling.alternativeMinor := rfl

theorem minor_nonzero : minor.det≠0 := by
  rw [minor_eq_alternative]
  exact OddRuling.AlternativeWitness.det_ne_zero

def leftInverse : OddRuling.M 448 := OddRuling.inv minor

theorem inverse_entries : ∀ i j : Fin 448,
    (leftInverse*minor) i j=(1 : OddRuling.M 448) i j := by
  intro i j
  have hB : OddRuling.AlternativeWitness.leftInverse * minor = 1 := by
    rw [minor_eq_alternative, OddRuling.AlternativeWitness.minor_eq_table]
    exact OddRuling.AlternativeWitness.left_inverse_mul
  have hproduct := Brent.Paper2.Residual.GaussianEliminationStages.inverse_mul_of_left_inverse
    minor OddRuling.AlternativeWitness.leftInverse hB
  exact congrFun (congrFun hproduct i) j

theorem eval_P {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (i j : Fin 448) :
    eval (point i) (MvPolynomial.map s (P a i j))=minor i j := by
  rw [minor,OddRankWitness.cache_eq]
  by_cases hi : i.val < 447
  · simp only [P,point,coords,hi,if_true,eval_row,ha,selectedRow]
    rw [OddRankWitness.witness_row,
      OddRulingCoefficient.witness_operator]
    rfl
  · simp [P,point,coords,hi]

theorem Q_nonzero {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (i : Fin 448) : MvPolynomial.map s (Q a i)≠0 := by
  by_cases hi : i.val < 447
  · simpa [Q,hi] using
      OddRankWitness.equation_nonzero s a ha (selectedRow i)
  · simp [Q,hi]

theorem eval_Q {R : Type*} [CommRing R] (s : R →+* OddRuling.F)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (i : Fin 448) : eval (point i) (MvPolynomial.map s (Q a i))=0 := by
  by_cases hi : i.val < 447
  · simp only [Q,point,coords,hi,if_true,eval_equation,ha,selectedRow]
    exact OddRankWitness.witness_equation (OddRuling.selected i)
  · simp [Q,point,coords,hi]

/-- Replace the quadratic ruling identities by one scalar coordinate.
All other assumptions are the original polynomial divisibilities. -/
theorem kernel {R L : Type*} [CommRing R] [Field L]
    (s : R →+* OddRuling.F) (j : R →+* L) (hj : Function.Injective j)
    (a : Data R) (ha : a.map s=OddRankWitness.witness)
    (v : Fin 448 → L)
    (hrows : ∀ i : Fin 296, i.val < 264 →
      MvPolynomial.map j (polyEquation a i) ∣
        ∑ k : Fin 448,v k • MvPolynomial.map j (polyRow a i k))
    (hcoord : v 0=0) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equations s j hj (P a) (Q a)
    (Q_nonzero s a ha) id point (eval_Q s a ha) _ v
  · intro w hw
    apply Closure.mulVec_zero_of_unit_det minor (Ne.isUnit minor_nonzero) w
    funext i
    have h := hw i
    change (∑ k : Fin 448,minor i k*w k)=0
    simpa only [id_eq,eval_P s a ha] using h
  · intro i
    by_cases hi : i.val < 447
    · simpa only [P,Q,hi,if_true] using hrows (selectedRow i)
        (selected_no_quadratic i hi)
    · have hz : (∑ k : Fin 448,v k • MvPolynomial.map j (P a i k))=0 := by
        simp only [P,hi,if_false]
        rw [Finset.sum_eq_single (0 : Fin 448)]
        · simp [hcoord]
        · intro k _ hk
          simp [hk]
        · simp
      rw [hz]
      exact dvd_zero _

/-- The alternative certificate applies to the actual ordered
characteristic-zero source, not an independently stipulated operator. -/
theorem physical_kernel (v : Fin 448 → K)
    (hrows : ∀ i : Fin 296, i.val < 264 →
      polyEquation OddRankActual.physical i ∣
        ∑ k : Fin 448,v k • polyRow OddRankActual.physical i k)
    (hcoord : v 0=0) : v=0 := by
  obtain ⟨a,he,hm⟩ := OddRankActual.lift_data ()
  apply kernel (mark ()) (emb ()) (emb_inj ()) a hm v _ hcoord
  intro i hi
  simp only [map_polyEquation,map_polyRow,he]
  exact hrows i hi

/-- Natural physical formulation: no quadratic ruling equation is
used. The single coordinate condition remains explicit. -/
theorem physical_kernel_of_rows (v : Fin 448 → K)
    (interior : ∀ i : Fin 296, i.val < 104 →
      polyEquation OddRankActual.physical i ∣
        ∑ k : Fin 448,v k • polyRow OddRankActual.physical i k)
    (finiteBoundary : ∀ i : Fin 64,
      AdjoinRoot.mk OddRankBoundary.genericQuadratic
        (OddRankElimination.boundaryNumerator v i)=0)
    (constantRows : ∀ i : Fin 296, 168≤i.val → i.val<264 →
      ∑ k : Fin 448,v k*row OddRankActual.physical 0 0 i k=0)
    (hcoord : v 0=0) : v=0 := by
  apply physical_kernel v _ hcoord
  intro i hi
  by_cases h : i.val < 104
  · exact interior i h
  · by_cases hb : i.val < 168
    · exact OddRankElimination.boundary_divisibility v i
        (by omega) hb (finiteBoundary _)
    · exact OddRankElimination.constant_divisibility v i
        (by omega) (constantRows i (by omega) hi)

end
end Brent.Paper2.Nonlinear.OddRankAlternative
