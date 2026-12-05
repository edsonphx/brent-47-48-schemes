import Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart
import Brent.Paper2.Early.RationalFamilies.TransportChecks
import Brent.Paper2.Early.RationalFamilies.LwhData

/-! Actual Laurent map inverses and cross-span witnesses. -/
namespace Brent.Paper2.Early.FamilyDegeneration.CrossTransport
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart (core entry primCoord homCoord lead)
open scoped BigOperators
open Matrix

abbrev V16 (K : Type*) := Fin 16 → K
abbrev M16 (K : Type*) := Matrix (Fin 16) (Fin 16) K
abbrev Poly16 := Fin 16 → Fin 16 → Coeffs

def coreSet : Finset (Fin 48) := Finset.univ.image core

structure InverseData where
  map : PolyMap
  inverse : Poly16
  denTwo : ℕ
  denT : ℕ
  pivotTwo : ℕ
  pivotT : ℕ

def pivot (D : InverseData) : Coeffs := monomial D.pivotT (2^D.pivotTwo)
def mapNum (D : InverseData) : Poly16 := fun i j => D.map.coeff (entry i) (entry j)
def polyMul (A B : Poly16) : Poly16 :=
  fun i j => sumCoeffs 16 (fun k => mul (A i k) (B k j))

def invCheck (D : InverseData) (left : Bool) (i j : Fin 16) : Prop :=
  equalCheck ((if left then polyMul D.inverse (mapNum D) else
    polyMul (mapNum D) D.inverse) i j) (if i = j then pivot D else []) = true

def denCheck (D : InverseData) : Prop :=
  equalCheck D.map.den (monomial D.denT (2^D.denTwo)) = true

instance (D : InverseData) (left : Bool) (i j : Fin 16) : Decidable (invCheck D left i j) := by
  unfold invCheck; infer_instance
instance (D : InverseData) : Decidable (denCheck D) := by
  unfold denCheck; infer_instance

structure InverseCertified (D : InverseData) : Prop where
  inverseChecks : ∀ left i j, invCheck D left i j
  denominator : denCheck D

section
variable {K : Type*} [Field K] [CharZero K]

def matEval (t : K) (A : Poly16) : M16 K := fun i j => eval t (A i j)

theorem matEval_mul (t : K) (A B : Poly16) :
    matEval t (polyMul A B) = matEval t A * matEval t B := by
  ext i j
  simp [matEval,polyMul,Matrix.mul_apply,eval_sumCoeffs,eval_mul]

theorem den_identity (D : InverseData) (C : InverseCertified D) (t : K) :
    eval t D.map.den = (2 : K)^D.denTwo * t^D.denT := by
  have h := equal_sound t _ _ C.denominator
  rw [eval_monomial] at h
  push_cast at h
  exact h

theorem pivot_identity (D : InverseData) (t : K) :
    eval t (pivot D) = (2 : K)^D.pivotTwo * t^D.pivotT := by
  simp [pivot,eval_monomial,Int.cast_pow]

theorem den_ne (D : InverseData) (C : InverseCertified D) (t : K) (ht : t ≠ 0) :
    eval t D.map.den ≠ 0 := by
  rw [den_identity D C t]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ht)

theorem pivot_ne (D : InverseData) (t : K) (ht : t ≠ 0) :
    eval t (pivot D) ≠ 0 := by
  rw [pivot_identity]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ht)

def forward (D : InverseData) (t : K) : M16 K :=
  (eval t D.map.den)⁻¹ • matEval t (mapNum D)

def backward (D : InverseData) (t : K) : M16 K :=
  (eval t D.map.den / eval t (pivot D)) • matEval t D.inverse

theorem forward_entry (D : InverseData) (t : K) (i j : Fin 16) :
    forward D t i j = D.map.at t (entry i) (entry j) := by
  simp [forward,matEval,mapNum,PolyMap.at,div_eq_mul_inv,mul_comm]

theorem checked_product (D : InverseData) (C : InverseCertified D) (t : K) (left : Bool) :
    (if left then matEval t D.inverse * matEval t (mapNum D) else
      matEval t (mapNum D) * matEval t D.inverse) =
      eval t (pivot D) • (1 : M16 K) := by
  have e : matEval t (if left then polyMul D.inverse (mapNum D) else
      polyMul (mapNum D) D.inverse) = eval t (pivot D) • (1 : M16 K) := by
    ext i j
    have h := equal_sound t _ _ (C.inverseChecks left i j)
    change eval t ((if left then polyMul D.inverse (mapNum D) else
      polyMul (mapNum D) D.inverse) i j) =
      eval t (if i = j then pivot D else []) at h
    by_cases he : i = j <;>
      simpa [matEval,Matrix.smul_apply,Matrix.one_apply,he,eval] using h
  cases left <;> simpa [matEval_mul] using e

theorem backward_forward (D : InverseData) (C : InverseCertified D) (t : K) (ht : t ≠ 0) :
    backward D t * forward D t = 1 := by
  have h := checked_product D C t true
  simp at h
  unfold backward forward
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h]
  have e : (eval t D.map.den / eval t (pivot D)) * (eval t D.map.den)⁻¹ *
      eval t (pivot D) = 1 := by
    field_simp [den_ne D C t ht,pivot_ne D t ht]
  rw [e,one_smul]

theorem forward_backward (D : InverseData) (C : InverseCertified D) (t : K) (ht : t ≠ 0) :
    forward D t * backward D t = 1 := by
  have h := checked_product D C t false
  simp at h
  unfold backward forward
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h]
  have e : (eval t D.map.den)⁻¹ * (eval t D.map.den / eval t (pivot D)) *
      eval t (pivot D) = 1 := by
    field_simp [den_ne D C t ht,pivot_ne D t ht]
  rw [e,one_smul]

def lwhFamily := Brent.Paper2.Early.RationalFamilies.Lwh.family

def lwhVec (t : K) (s : Fin 48) (m : Fin 3) : V16 K :=
  fun a => eval t (factor lwhFamily m (entry a) s) / eval t lwhFamily.den

def pullNum (D : InverseData) (s : Fin 48) (m : Fin 3) (a : Fin 16) : Coeffs :=
  sumCoeffs 16 (fun k => mul (D.inverse a k) (factor lwhFamily m (entry k) s))

def pullback (D : InverseData) (t : K) (s : Fin 48) (m : Fin 3) : V16 K :=
  backward D t *ᵥ lwhVec t s m

def pullScale (D : InverseData) (t : K) : K :=
  eval t D.map.den / eval t (pivot D) / eval t lwhFamily.den

theorem lwh_den_ne (t : K) (ht : t ≠ 0) : eval t lwhFamily.den ≠ 0 := by
  change eval t [0,8] ≠ 0
  simp [eval,ht]

theorem pullScale_ne (D : InverseData) (C : InverseCertified D) (t : K) (ht : t ≠ 0) :
    pullScale D t ≠ 0 :=
  div_ne_zero (div_ne_zero (den_ne D C t ht) (pivot_ne D t ht)) (lwh_den_ne t ht)

theorem pullback_entry (D : InverseData) (C : InverseCertified D) (t : K) (ht : t ≠ 0)
    (s : Fin 48) (m : Fin 3) (a : Fin 16) :
    pullback D t s m a = pullScale D t * eval t (pullNum D s m a) := by
  unfold pullback pullScale pullNum backward matEval lwhVec Matrix.mulVec dotProduct
  simp only [Matrix.smul_apply,smul_eq_mul,eval_sumCoeffs,eval_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  field_simp [den_ne D C t ht,pivot_ne D t ht,lwh_den_ne t ht] <;> ring

end

structure OutsideChoice where
  mode : Fin 3
  covector : Fin 8
  constant : ℤ
  exponent : ℕ
structure OmittedChoice where
  pivot : ℤ
  constant : ℤ
  exponent : ℕ

structure CrossData where
  chart : PrimitiveChart.Data
  support : Finset (Fin 48)
  maps : Fin 3 → InverseData
  covector : Fin 3 → Fin 8 → Fin 16 → ℤ
  outside : Fin 48 → Fin 2 → OutsideChoice
  omitted : Fin 16 → Fin 3 → OmittedChoice

def annCheck (D : CrossData) (s : Fin 16) (m : Fin 3) (i : Fin 8) : Prop :=
  equalCheck (sumCoeffs 16 (fun a => scale (D.covector m i a)
    (D.chart.primitive s m a))) [] = true ∧
  (∑ a : Fin 16, D.covector m i a * lead D.chart s m a) = 0

def outsideCheck (D : CrossData) (s : Fin 48) (j : Fin 2) : Prop :=
  let w := D.outside s j
  equalCheck (sumCoeffs 16 (fun a => scale (D.covector w.mode w.covector a)
    (pullNum (D.maps w.mode) s w.mode a))) (monomial w.exponent w.constant) = true ∧
    w.constant ≠ 0

def outsideModesCheck (D : CrossData) (s : Fin 48) : Prop :=
  (D.outside s 0).mode ≠ (D.outside s 1).mode

def omittedCheck (D : CrossData) (s : Fin 16) (m : Fin 3) (a : Fin 16) : Prop :=
  let w := D.omitted s m
  equalCheck (scale w.pivot (pullNum (D.maps m) (core s) m a))
    (mul (monomial w.exponent w.constant) (D.chart.primitive s m a)) = true ∧
    w.pivot ≠ 0 ∧ w.constant ≠ 0 ∧ D.chart.degree s m = 0

instance (D : CrossData) (s : Fin 16) (m : Fin 3) (i : Fin 8) : Decidable (annCheck D s m i) := by
  unfold annCheck; infer_instance
instance (D : CrossData) (s : Fin 48) (j : Fin 2) : Decidable (outsideCheck D s j) := by
  unfold outsideCheck; infer_instance
instance (D : CrossData) (s : Fin 48) : Decidable (outsideModesCheck D s) := by
  unfold outsideModesCheck; infer_instance
instance (D : CrossData) (s : Fin 16) (m : Fin 3) (a : Fin 16) : Decidable (omittedCheck D s m a) := by
  unfold omittedCheck; infer_instance

structure CrossCertified (D : CrossData) : Prop where
  chart : PrimitiveChart.Certified D.chart
  maps : ∀ m, InverseCertified (D.maps m)
  annihilates : ∀ s, core s ∈ D.support → ∀ m i, annCheck D s m i
  outside : ∀ s, s ∉ coreSet → ∀ j, outsideCheck D s j
  outsideModes : ∀ s, s ∉ coreSet → outsideModesCheck D s
  omitted : ∀ s, core s ∉ D.support → ∀ m a, omittedCheck D s m a

section
variable {K : Type*} [Field K] [CharZero K]

def dot (r : Fin 16 → ℤ) (v : V16 K) : K := ∑ a, (r a : K)*v a

theorem dot_primitive_zero (D : CrossData) (C : CrossCertified D) (h : K)
    (s : Fin 16) (hs : core s ∈ D.support) (m : Fin 3) (i : Fin 8) :
    dot (D.covector m i) (primCoord D.chart h s m) = 0 := by
  have e := equal_sound h _ _ (C.annihilates s hs m i).1
  simpa only [dot,primCoord,eval_sumCoeffs,eval_scale,eval] using e

theorem dot_infinity_zero (D : CrossData) (C : CrossCertified D)
    (s : Fin 16) (hs : core s ∈ D.support) (m : Fin 3) (i : Fin 8) :
    dot (D.covector m i) (homCoord D.chart (0 : K) s m) = 0 := by
  have e := (C.annihilates s hs m i).2
  have he := congrArg (fun x : ℤ => (x : K)) e
  simpa only [dot,homCoord,PrimitiveChart.cast_eval_zero,lead,Int.cast_sum,
    Int.cast_mul,Int.cast_zero] using he

theorem outside_dot_nonzero (D : CrossData) (C : CrossCertified D) (t : K) (ht : t ≠ 0)
    (s : Fin 48) (hs : s ∉ coreSet) (j : Fin 2) :
    let w := D.outside s j
    dot (D.covector w.mode w.covector) (pullback (D.maps w.mode) t s w.mode) ≠ 0 := by
  let w := D.outside s j
  have h := C.outside s hs j
  change equalCheck (sumCoeffs 16 (fun a => scale (D.covector w.mode w.covector a)
    (pullNum (D.maps w.mode) s w.mode a))) (monomial w.exponent w.constant) = true ∧
    w.constant ≠ 0 at h
  have e := equal_sound t _ _ h.1
  rw [eval_sumCoeffs,eval_monomial] at e
  simp only [eval_scale] at e
  change dot (D.covector w.mode w.covector)
    (pullback (D.maps w.mode) t s w.mode) ≠ 0
  have he : dot (D.covector w.mode w.covector) (pullback (D.maps w.mode) t s w.mode) =
      pullScale (D.maps w.mode) t *
        (∑ a : Fin 16, (D.covector w.mode w.covector a : K) *
          eval t (pullNum (D.maps w.mode) s w.mode a)) := by
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [pullback_entry _ (C.maps w.mode) t ht]
    ring
  rw [he,e]
  have hc : (w.constant : K) ≠ 0 := by exact_mod_cast h.2
  exact mul_ne_zero (pullScale_ne _ (C.maps w.mode) t ht) (mul_ne_zero hc (pow_ne_zero _ ht))

theorem covector_excludes_proportional (r : Fin 16 → ℤ) (x y : V16 K)
    (hx : dot r x = 0) (hy : dot r y ≠ 0) :
    ¬ ∃ z : K, y = z • x := by
  rintro ⟨z,rfl⟩
  apply hy
  unfold dot at *
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ = z * (∑ a : Fin 16, (r a : K)*x a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = 0 := by rw [hx,mul_zero]

theorem eval_constant (p : Coeffs) (hp : p.length ≤ 1) (t h : K) :
    eval t p = eval h p := by
  cases p with
  | nil => rfl
  | cons a p =>
    have hnil : p = [] := by
      apply List.length_eq_zero.mp
      simp at hp
      omega
    subst p
    simp [eval]

theorem omitted_projective (D : CrossData) (C : CrossCertified D) (t h : K)
    (ht : t ≠ 0) (s : Fin 16) (hs : core s ∉ D.support) (m : Fin 3) :
    ∃ z : K, z ≠ 0 ∧ pullback (D.maps m) t (core s) m =
      z • primCoord D.chart h s m := by
  let w := D.omitted s m
  let z := pullScale (D.maps m) t * ((w.constant : K)*t^w.exponent/(w.pivot : K))
  have h0 := C.omitted s hs m 0
  have hp : (w.pivot : K) ≠ 0 := by exact_mod_cast h0.2.1
  have hc : (w.constant : K) ≠ 0 := by exact_mod_cast h0.2.2.1
  refine ⟨z,mul_ne_zero (pullScale_ne _ (C.maps m) t ht)
    (div_ne_zero (mul_ne_zero hc (pow_ne_zero _ ht)) hp),?_⟩
  funext a
  have hcert := C.omitted s hs m a
  have e := equal_sound t _ _ hcert.1
  rw [eval_scale,eval_mul,eval_monomial] at e
  have hd : (D.chart.primitive s m a).length ≤ 1 := by
    have hdeg := C.chart.degrees s m a
    change (D.chart.primitive s m a).length ≤ D.chart.degree s m+1 at hdeg
    rw [hcert.2.2.2] at hdeg
    exact hdeg
  have et := eval_constant (D.chart.primitive s m a) hd t h
  rw [et] at e
  rw [pullback_entry _ (C.maps m) t ht]
  simp only [Pi.smul_apply,smul_eq_mul,z,primCoord]
  field_simp [hp]
  linear_combination (pullScale (D.maps m) t)*e

end
end Brent.Paper2.Early.FamilyDegeneration.CrossTransport
