import Brent.Paper2.Nonlinear.CyclicAlternatingForms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Transport of the four-vector cyclic basis through the original
scaled donor chain and a genuine matrix change of coordinates. -/
namespace Brent.Paper2.Nonlinear.CyclicAlternatingForms

open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

private theorem diagonal_unit (d : Fin 4 → K) (hd : ∀ i, d i≠0) :
    IsUnit (Matrix.diagonal d) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)

theorem cyclic_smul (X : M (K:=K)) (v : Fin 4 → K) (c : K) :
    cyclic (c • X) v=cyclic X v*Matrix.diagonal (fun i : Fin 4 => c^i.val) := by
  ext i j
  fin_cases j <;>
    simp [cyclic,Matrix.mul_diagonal,Matrix.smul_mulVec,Matrix.mulVec_smul,
      smul_smul,smul_eq_mul,pow_two,pow_succ,mul_assoc,mul_comm,mul_left_comm]

theorem cyclic_unit_smul (X : M (K:=K)) (v : Fin 4 → K) (c : K)
    (h : IsUnit (cyclic X v)) (hc : c≠0) :
    IsUnit (cyclic (c • X) v) := by
  rw [cyclic_smul]
  exact h.mul (diagonal_unit _ (fun i => pow_ne_zero i.val hc))

theorem cyclic_transport (X L Y : M (K:=K)) (v : Fin 4 → K)
    (h : X*L=L*Y) :
    cyclic X (L.mulVec v)=L*cyclic Y v := by
  have ha (w : Fin 4 → K) :
      X.mulVec (L.mulVec w)=L.mulVec (Y.mulVec w) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h]
  ext i j
  fin_cases j
  · rfl
  · change (X.mulVec (L.mulVec v)) i=(L.mulVec (Y.mulVec v)) i
    rw [ha]
  · change (X.mulVec (X.mulVec (L.mulVec v))) i=
      (L.mulVec (Y.mulVec (Y.mulVec v))) i
    rw [ha,ha]
  · change (X.mulVec (X.mulVec (X.mulVec (L.mulVec v)))) i=
      (L.mulVec (Y.mulVec (Y.mulVec (Y.mulVec v)))) i
    rw [ha,ha,ha]

theorem cyclic_unit_transport (X L Y : M (K:=K)) (v : Fin 4 → K)
    (hL : IsUnit L) (hv : IsUnit (cyclic Y v)) (h : X*L=L*Y) :
    IsUnit (cyclic X (L.mulVec v)) := by
  rw [cyclic_transport X L Y v h]
  exact hL.mul hv

/-- The first transition may carry the original determinant scalar.
The same scalar then appears in the last three Krylov columns. -/
theorem cyclic_chain (X C : M (K:=K)) (d : K)
    (h0 : X.mulVec (fun i => C i 0)=d • (fun i => C i 1))
    (h1 : X.mulVec (fun i => C i 1)=(fun i => C i 2))
    (h2 : X.mulVec (fun i => C i 2)=(fun i => C i 3)) :
    cyclic X (fun i => C i 0)=C*Matrix.diagonal ![1,d,d,d] := by
  ext i j
  fin_cases j <;>
    simp [cyclic,Matrix.mul_diagonal,h0,h1,h2,Matrix.mulVec_smul,
      smul_eq_mul,mul_comm]

theorem cyclic_unit_chain (X C : M (K:=K)) (d : K)
    (hC : IsUnit C) (hd : d≠0)
    (h0 : X.mulVec (fun i => C i 0)=d • (fun i => C i 1))
    (h1 : X.mulVec (fun i => C i 1)=(fun i => C i 2))
    (h2 : X.mulVec (fun i => C i 2)=(fun i => C i 3)) :
    IsUnit (cyclic X (fun i => C i 0)) := by
  rw [cyclic_chain X C d h0 h1 h2]
  apply hC.mul
  apply diagonal_unit
  intro i
  fin_cases i <;> simp [hd]


theorem cyclic_seed_smul (X : M (K:=K)) (v : Fin 4 → K) (c : K) :
    cyclic X (c • v)=cyclic X v*Matrix.diagonal (fun _ : Fin 4 => c) := by
  ext i j
  fin_cases j <;>
    simp [cyclic,Matrix.mul_diagonal,Matrix.mulVec_smul,smul_eq_mul,mul_comm]

theorem cyclic_unit_seed_smul (X : M (K:=K)) (v : Fin 4 → K) (c : K)
    (h : IsUnit (cyclic X v)) (hc : c≠0) :
    IsUnit (cyclic X (c • v)) := by
  rw [cyclic_seed_smul]
  exact h.mul (diagonal_unit _ (fun _ => hc))

variable {F : Type*} [Field F] [CharZero F]

theorem cyclic_map (f : K →+* F) (X : M (K:=K)) (v : Fin 4 → K) :
    (cyclic X v).map f=cyclic (X.map f) (fun i => f (v i)) := by
  ext i j
  fin_cases j <;>
    simp [cyclic,Matrix.map_apply,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem matrix_unit_map (f : K →+* F) (C : M (K:=K)) (h : IsUnit C) :
    IsUnit (C.map f) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  change IsUnit ((f.mapMatrix C).det)
  rw [← RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h).map f

theorem matrix_unit_of_map (f : K →+* F) (C : M (K:=K))
    (h : IsUnit (C.map f)) : IsUnit C := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  apply hn
  change (f.mapMatrix C).det=0
  rw [← RingHom.map_det,hz,map_zero]

end Brent.Paper2.Nonlinear.CyclicAlternatingForms
