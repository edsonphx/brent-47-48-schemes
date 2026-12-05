import Brent.Paper2.RestrictedTangents.External.Data
import Brent.Paper2.Early.RationalFamilies.Chart1Data
import Brent.Paper2.Early.RationalFamilies.Chart2Data
import Brent.Paper2.Early.RationalFamilies.Chart3Data
import Brent.Paper2.Early.RationalFamilies.Chart4Data
import Brent.Paper2.Early.RationalFamilies.Surface1Data
import Brent.Paper2.Early.RationalFamilies.Surface2Data
import Brent.Paper2.Early.RationalFamilies.Surface3Data
import Brent.Paper2.Early.RationalFamilies.Surface4Data
import Brent.Paper2.Orbit.Coefficients
import Brent.Paper2.Jacobian
import Brent.DeformationJets

/-! Actual first-order coefficients of the LWH curve and the four stored,
transported rational charts. All rows use the original ordered Brent
coordinates; no separately supplied derivative matrix is trusted. -/
namespace Brent.Paper2.RestrictedTangents.Transverse
open Brent Brent.Paper2.Early.RationalFamilies
open TrivSqZeroExt

/-- Horner evaluation of the formal derivative, in one pass. -/
def derivativeEval {K : Type*} [CommRing K] (t : K) : Coeffs → K
  | [] => 0
  | _ :: p => eval t p + t * derivativeEval t p

theorem eval_dual {K : Type*} [CommRing K] (t : K) (p : Coeffs) :
    eval (⟨t,1⟩ : DualNumber K) p = ⟨eval t p, derivativeEval t p⟩ := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [eval, ih]
    apply TrivSqZeroExt.ext
    · simp [eval, fst_mul]
    · simp [derivativeEval, DualNumber.snd_mul, add_comm]

def quotientVelocity {K : Type*} [Field K] (t : K) (N D : Coeffs) : K :=
  (derivativeEval t N * eval t D - eval t N * derivativeEval t D) / (eval t D)^2

/-- The displayed derivative is the exact first-order quotient, not a
finite-difference approximation. -/
theorem quotient_dual {K : Type*} [Field K] (t : K) (N D : Coeffs)
    (hd : eval t D ≠ 0) :
    (⟨eval t N / eval t D, quotientVelocity t N D⟩ : DualNumber K) *
      eval (⟨t,1⟩ : DualNumber K) D = eval (⟨t,1⟩ : DualNumber K) N := by
  rw [eval_dual,eval_dual]
  apply TrivSqZeroExt.ext
  · simp [fst_mul]
    field_simp [hd]
  · simp [DualNumber.snd_mul, quotientVelocity]
    field_simp [hd] <;> ring

def familyVelocity {K : Type*} [Field K] (f : Family) (t : K) : Dec K where
  u s a := quotientVelocity t (f.u a s) f.den
  v s a := quotientVelocity t (f.v a s) f.den
  w s a := quotientVelocity t (f.w a s) f.den

def zeroPoint {K : Type*} [Zero K] : Dec K :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

def transportVelocity {K : Type*} [Field K]
    (S : Finset Terms) (M : LinearMaps K) (w : Terms → Weight)
    (f : Family) (t : K) : Dec K :=
  patch S zeroPoint (scalePair (fun s => (w s).at t)
    (fun s => (w s).inv.at t) (applyMaps M (familyVelocity f (0 : K))))

def chartVelocity {K : Type*} [Field K] (j : Fin 4) (t : K) : Dec K :=
  match j.val with
  | 0 => transportVelocity Surface1.support (Surface1.maps t) Surface1.correction Chart1.family t
  | 1 => transportVelocity Surface2.support (Surface2.maps t) Surface2.correction Chart2.family t
  | 2 => transportVelocity Surface3.support (Surface3.maps t) Surface3.correction Chart3.family t
  | 3 => transportVelocity Surface4.support (Surface4.maps t) Surface4.correction Chart4.family t
  | _ => zeroPoint

def curveVelocity {K : Type*} [Field K] (t : K) : Dec K :=
  familyVelocity Lwh.family t

abbrev V := Variable (Fin 4) (Fin 48)

/-- Rows 0..140 are selected actual symmetry generators, row 141 is
the LWH curve velocity, rows 142..145 are the four transported chart
velocities, and row 146 is the independent external-support witness. -/
def rows {K : Type*} [Field K] (t : K)
    (dir : Fin 141 → Orbit.Generator 48) : Matrix (Fin 147) V K :=
  fun i x =>
    if h : i.val < 141 then
      Orbit.coefficient (point Lwh.family t) (dir ⟨i.val,h⟩) x
    else if i.val = 141 then (curveVelocity t).coordinates x
    else if h : i.val < 146 then
      (chartVelocity ⟨i.val-142,by omega⟩ t).coordinates x
    else (External.variation t).coordinates x

def projected {K : Type*} [Field K] (t : K)
    (dir : Fin 141 → Orbit.Generator 48) (cols : Fin 147 → Fin 2304) :
    Matrix (Fin 147) (Fin 147) K :=
  (rows t dir).submatrix id (fun j => (variableNumber 48).symm (cols j))

end Brent.Paper2.RestrictedTangents.Transverse
