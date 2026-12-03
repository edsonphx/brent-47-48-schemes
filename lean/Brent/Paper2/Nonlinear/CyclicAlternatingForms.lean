import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! Alternating forms intertwining a cyclic four-dimensional operator.
Both orientations use the same cyclic basis; no distinct-root
assumption or separately chosen dual cyclic vector is needed. -/
namespace Brent.Paper2.Nonlinear.CyclicAlternatingForms

open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]
abbrev M := Matrix (Fin 4) (Fin 4) K

def companion (c : Fin 4 → K) : M (K:=K) :=
  !![0,0,0,c 0; 1,0,0,c 1; 0,1,0,c 2; 0,0,1,c 3]

private theorem skew_diagonal (S : M (K:=K)) (hs : S.transpose= -S)
    (i : Fin 4) : S i i=0 := by
  have h := congrArg (fun T : M (K:=K) => T i i) hs
  change S i i= -S i i at h
  linear_combination h / 2

private theorem skew_zero_of_upper (S : M (K:=K)) (hs : S.transpose= -S)
    (h01 : S 0 1=0) (h02 : S 0 2=0) (h03 : S 0 3=0)
    (h12 : S 1 2=0) (h13 : S 1 3=0) (h23 : S 2 3=0) : S=0 := by
  have hd := skew_diagonal S hs
  ext i j
  have hij := congrArg (fun T : M (K:=K) => T i j) hs
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply,Matrix.neg_apply,hd,h01,h02,h03,h12,h13,h23]
      at hij ⊢ <;> linear_combination hij

theorem right_companion_zero (S : M (K:=K)) (c : Fin 4 → K)
    (hs : S.transpose= -S)
    (h : S*companion c=(companion c).transpose*S) : S=0 := by
  have hd := skew_diagonal S hs
  have ht (i j : Fin 4) : S j i= -S i j :=
    congrArg (fun T : M (K:=K) => T i j) hs
  have he (i j : Fin 4) := congrArg (fun T : M (K:=K) => T i j) h
  have h01 : S 0 1=0 := by
    have e := he 0 0
    simp [companion,Matrix.mul_apply,Fin.sum_univ_succ] at e
    linear_combination e / 2 + ht 0 1 / 2
  have h02 : S 0 2=0 := by
    have e := he 0 1
    simpa [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd] using e
  have h12 : S 1 2=0 := by
    have e := he 1 1
    simp [companion,Matrix.mul_apply,Fin.sum_univ_succ] at e
    linear_combination e / 2 + ht 1 2 / 2
  have h03 : S 0 3=0 := by
    have e := he 0 2
    simpa [companion,Matrix.mul_apply,Fin.sum_univ_succ,h12] using e
  have h13 : S 1 3=0 := by
    have e := he 1 2
    simpa [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd] using e
  have h23 : S 2 3=0 := by
    have e := he 2 2
    simp [companion,Matrix.mul_apply,Fin.sum_univ_succ] at e
    linear_combination e / 2 + ht 2 3 / 2
  exact skew_zero_of_upper S hs h01 h02 h03 h12 h13 h23

theorem left_companion_zero (S : M (K:=K)) (c : Fin 4 → K)
    (hs : S.transpose= -S)
    (h : companion c*S=S*(companion c).transpose) : S=0 := by
  have hd := skew_diagonal S hs
  have ht (i j : Fin 4) : S j i= -S i j :=
    congrArg (fun T : M (K:=K) => T i j) hs
  have he (i j : Fin 4) := congrArg (fun T : M (K:=K) => T i j) h
  have h23 : S 2 3=0 := by
    have e := he 3 3
    simp [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd] at e
    linear_combination e / 2 + ht 2 3 / 2
  have h32 : S 3 2=0 := by simpa only [h23,neg_zero] using ht 2 3
  have h12 : S 1 2=0 := by
    have e := he 2 2
    simp [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd,h23,h32] at e
    linear_combination e / 2 + ht 1 2 / 2
  have h13 : S 1 3=0 := by
    have e := he 2 3
    simpa [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd,h23] using e
  have h31 : S 3 1=0 := by simpa only [h13,neg_zero] using ht 1 3
  have h01 : S 0 1=0 := by
    have e := he 1 1
    simp [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd,h13,h31] at e
    linear_combination e / 2 + ht 0 1 / 2
  have h03 : S 0 3=0 := by
    have e := he 1 3
    simpa [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd,h12,h13] using e
  have h02 : S 0 2=0 := by
    have e := he 1 2
    simpa [companion,Matrix.mul_apply,Fin.sum_univ_succ,hd,h13,h32] using e
  exact skew_zero_of_upper S hs h01 h02 h03 h12 h13 h23

/-- Transport the alternating intertwiner to the original cyclic basis. -/
theorem right_zero_of_companion (X S C : M (K:=K)) (c : Fin 4 → K)
    (hC : IsUnit C) (hXC : X*C=C*companion c)
    (hs : S.transpose= -S) (h : S*X=X.transpose*S) : S=0 := by
  let Ci : M (K:=K) := ↑hC.unit⁻¹
  have hCC : C*Ci=1 := by
    simpa only [hC.unit_spec] using hC.unit.mul_inv
  have hCt : Ci.transpose*C.transpose=1 := by
    rw [← Matrix.transpose_mul,hCC,Matrix.transpose_one]
  have hskew : (C.transpose*S*C).transpose= -(C.transpose*S*C) := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hs,
      neg_mul,mul_neg,mul_assoc]
  have hcomp : (C.transpose*S*C)*companion c=
      (companion c).transpose*(C.transpose*S*C) := by
    calc
      _ = C.transpose*S*(C*companion c) := by noncomm_ring
      _ = C.transpose*(S*X)*C := by rw [← hXC]; noncomm_ring
      _ = C.transpose*(X.transpose*S)*C := by rw [h]
      _ = (X*C).transpose*S*C := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = _ := by rw [hXC,Matrix.transpose_mul]; noncomm_ring
  have hz := right_companion_zero (C.transpose*S*C) c hskew hcomp
  calc
    S = (Ci.transpose*C.transpose)*S*(C*Ci) := by rw [hCt,hCC]; simp
    _ = Ci.transpose*(C.transpose*S*C)*Ci := by noncomm_ring
    _ = 0 := by rw [hz]; simp

/-- The dual orientation uses the inverse of the same cyclic basis. -/
theorem left_zero_of_companion (X S C : M (K:=K)) (c : Fin 4 → K)
    (hC : IsUnit C) (hXC : X*C=C*companion c)
    (hs : S.transpose= -S) (h : X*S=S*X.transpose) : S=0 := by
  let Ci : M (K:=K) := ↑hC.unit⁻¹
  have hCC : C*Ci=1 := by
    simpa only [hC.unit_spec] using hC.unit.mul_inv
  have hCiC : Ci*C=1 := by
    simpa only [hC.unit_spec] using hC.unit.inv_mul
  have hshift : companion c*Ci=Ci*X := by
    calc
      _ = (Ci*C)*companion c*Ci := by rw [hCiC,one_mul]
      _ = Ci*(C*companion c)*Ci := by noncomm_ring
      _ = Ci*(X*C)*Ci := by rw [← hXC]
      _ = Ci*X*(C*Ci) := by noncomm_ring
      _ = _ := by rw [hCC,mul_one]
  have hskew : (Ci*S*Ci.transpose).transpose= -(Ci*S*Ci.transpose) := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hs,
      neg_mul,mul_neg,mul_assoc]
  have hcomp : companion c*(Ci*S*Ci.transpose)=
      (Ci*S*Ci.transpose)*(companion c).transpose := by
    calc
      _ = (companion c*Ci)*S*Ci.transpose := by noncomm_ring
      _ = Ci*(X*S)*Ci.transpose := by rw [hshift]; noncomm_ring
      _ = Ci*(S*X.transpose)*Ci.transpose := by rw [h]
      _ = Ci*S*(Ci*X).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = _ := by rw [← hshift,Matrix.transpose_mul]; noncomm_ring
  have hz := left_companion_zero (Ci*S*Ci.transpose) c hskew hcomp
  have hCt : Ci.transpose*C.transpose=1 := by
    rw [← Matrix.transpose_mul,hCC,Matrix.transpose_one]
  calc
    S = (C*Ci)*S*(Ci.transpose*C.transpose) := by rw [hCC,hCt]; simp
    _ = C*(Ci*S*Ci.transpose)*C.transpose := by noncomm_ring
    _ = 0 := by rw [hz]; simp

/-- Four successive vectors of the operator. -/
def cyclic (X : M (K:=K)) (v : Fin 4 → K) : M (K:=K) :=
  fun i j => ![v i,(X.mulVec v) i,(X.mulVec (X.mulVec v)) i,
    (X.mulVec (X.mulVec (X.mulVec v))) i] j

theorem cyclic_companion (X : M (K:=K)) (v : Fin 4 → K)
    (hC : IsUnit (cyclic X v)) :
    ∃ c : Fin 4 → K, X*cyclic X v=cyclic X v*companion c := by
  let C := cyclic X v
  let Ci : M (K:=K) := ↑hC.unit⁻¹
  let w : Fin 4 → K := X.mulVec (fun i => C i 3)
  let c : Fin 4 → K := Ci.mulVec w
  have hCC : C*Ci=1 := by
    simpa only [hC.unit_spec] using hC.unit.mul_inv
  have hc : C.mulVec c=w := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec,hCC,Matrix.one_mulVec]
  refine ⟨c,?_⟩
  change X*C=C*companion c
  ext i j
  fin_cases j
  · simp [C,cyclic,companion,Matrix.mul_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ]
  · simp [C,cyclic,companion,Matrix.mul_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ]
  · simp [C,cyclic,companion,Matrix.mul_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ]
  · simpa [w,companion,Matrix.mul_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] using (congrFun hc i).symm

theorem right_zero_of_cyclic (X S : M (K:=K)) (v : Fin 4 → K)
    (hC : IsUnit (cyclic X v)) (hs : S.transpose= -S)
    (h : S*X=X.transpose*S) : S=0 := by
  obtain ⟨c,hc⟩ := cyclic_companion X v hC
  exact right_zero_of_companion X S (cyclic X v) c hC hc hs h

theorem left_zero_of_cyclic (X S : M (K:=K)) (v : Fin 4 → K)
    (hC : IsUnit (cyclic X v)) (hs : S.transpose= -S)
    (h : X*S=S*X.transpose) : S=0 := by
  obtain ⟨c,hc⟩ := cyclic_companion X v hC
  exact left_zero_of_companion X S (cyclic X v) c hC hc hs h

end Brent.Paper2.Nonlinear.CyclicAlternatingForms
