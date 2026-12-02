import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Lean.Elab.Tactic.Omega

/-! The original graded cyclic-coordinate algebra, separated from the
rational anchor computations and relative transport construction.
All existing qualified names, definitions and algebraic statements are
preserved. The shared eight-dimensional anchor index is unchanged.
-/
namespace Brent.Paper2.Residual.RationalAnchor
abbrev I := Fin 8
end Brent.Paper2.Residual.RationalAnchor

namespace Brent.Paper2.Residual.RelativeSpectralCoordinates
open scoped BigOperators
open RationalAnchor (I)
abbrev M (K : Type*) := Matrix I I K

section Algebra
variable {K : Type*} [CommRing K]

/-- A matrix of grade e has no entries in the other grade. -/
def Graded (e : Nat) (A : M K) : Prop :=
  ∀ i j : I, (i.val/4+j.val/4)%2≠e → A i j=0

theorem graded_sub {e : Nat} {A B : M K}
    (hA : Graded e A) (hB : Graded e B) : Graded e (A-B) := by
  intro i j h
  simp [Matrix.sub_apply,hA i j h,hB i j h]

theorem graded_smul {e : Nat} {A : M K} (hA : Graded e A) (c : K) :
    Graded e (c • A) := by
  intro i j h
  simp [Matrix.smul_apply,hA i j h]

theorem graded_sum {e : Nat} {ι : Type*} (s : Finset ι)
    (A : ι → M K) (hA : ∀ i ∈ s, Graded e (A i)) :
    Graded e (∑ i ∈ s,A i) := by
  intro i j h
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  exact hA k hk i j h

theorem graded_mul {e f : Nat} {A B : M K}
    (hA : Graded e A) (hB : Graded f B) :
    Graded ((e+f)%2) (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : (i.val/4+k.val/4)%2=e
  · by_cases hj : (k.val/4+j.val/4)%2=f
    · exfalso
      apply hij
      omega
    · rw [hB k j hj,mul_zero]
  · rw [hA i k hi,zero_mul]

theorem graded_one : Graded 0 (1 : M K) := by
  intro i j h
  have hn : i≠j := by
    intro he
    subst j
    apply h
    omega
  simp [Matrix.one_apply,hn]

theorem graded_pow (G : M K) (hG : Graded 1 G) (n : Nat) :
    Graded (n%2) (G^n) := by
  induction n with
  | zero => simpa using (graded_one (K:=K))
  | succ n ih =>
    rw [pow_succ]
    have hh := graded_mul ih hG
    rwa [show (n%2+1)%2=(n+1)%2 by omega] at hh

theorem graded_basis (G R : M K) (hG : Graded 1 G) (hR : Graded 0 R)
    (e : Fin 2) (j : Fin 4) : Graded e.val (G^(2*j.val+e.val)*R) := by
  have h := graded_mul (graded_pow G hG (2*j.val+e.val)) hR
  rwa [show ((2*j.val+e.val)%2+0)%2=e.val by omega] at h

/-- The first row of the successive powers, before multiplying by
the reference. Its unit determinant certifies cyclicity. -/
def krylov (G : M K) : M K := fun k j => (G^k.val) 0 j

def rowBasis (G R : M K) (e : Fin 2) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => (G^(2*j.val+e.val)*R) 0 (Fin.ofNat 8 (i.val+4*e.val))

def rowData (A : M K) (e : Fin 2) : Fin 4 → K :=
  fun i => A 0 (Fin.ofNat 8 (i.val+4*e.val))

theorem row_zero_of_grade (A : M K) (e : Fin 2)
    (hA : Graded e.val A) (hz : rowData A e=0) (j : I) : A 0 j=0 := by
  by_cases h : (j.val/4)%2=e.val
  · let i : Fin 4 := Fin.ofNat 4 j.val
    have hi : Fin.ofNat 8 (i.val+4*e.val)=j := by
      apply Fin.ext
      have hj := j.isLt
      have he := e.isLt
      simp [i,Fin.ofNat]
      omega
    have hh := congrFun hz i
    simpa only [rowData,hi,Pi.zero_apply] using hh
  · exact hA 0 j (by simpa using h)

theorem krylov_mul_zero (G A : M K) (hC : Commute G A)
    (hrow : ∀ j : I, A 0 j=0) : krylov G*A=0 := by
  ext k j
  change ((G^k.val)*A) 0 j=0
  rw [(hC.pow_left k.val).eq,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rw [hrow,zero_mul]

theorem eq_of_cyclic_row (G R Ri A B : M K)
    (hR : Ri*R=1) (hRi : R*Ri=1) (hG : IsUnit (krylov G))
    (hA : Commute G (A*Ri)) (hB : Commute G (B*Ri))
    (hrow : ∀ j : I, A 0 j=B 0 j) : A=B := by
  let D := (A-B)*Ri
  have hD : Commute G D := by
    rw [show D=A*Ri-B*Ri by simp [D,sub_mul]]
    exact hA.sub_right hB
  have hz : ∀ j : I,D 0 j=0 := by
    intro j
    simp only [D,Matrix.mul_apply,Matrix.sub_apply,hrow,sub_self,zero_mul,
      Finset.sum_const_zero]
  have hk := krylov_mul_zero G D hD hz
  obtain ⟨U,hU⟩ := hG
  have hd := congrArg (fun X : M K => (↑U⁻¹ : M K)*X) hk
  dsimp only at hd
  rw [← hU,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,mul_zero] at hd
  have hzero : A-B=0 := by
    have h := congrArg (fun X : M K => X*R) hd
    simpa [D,Matrix.mul_assoc,hR] using h
  exact sub_eq_zero.mp hzero

theorem power_normalized_commutes (G R Ri : M K) (hR : R*Ri=1)
    (e : Fin 2) (c : Fin 4 → K) :
    Commute G ((∑ l : Fin 4,c l • (G^(2*l.val+e.val)*R))*Ri) := by
  have he : (∑ l : Fin 4,c l • (G^(2*l.val+e.val)*R))*Ri=
      ∑ l : Fin 4,c l • G^(2*l.val+e.val) := by
    simp [Finset.sum_mul,Matrix.smul_mul,Matrix.mul_assoc,hR]
  rw [he]
  show G*(∑ l : Fin 4,c l • G^(2*l.val+e.val))=
    (∑ l : Fin 4,c l • G^(2*l.val+e.val))*G
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_smul,Matrix.smul_mul,(Commute.refl G).pow_right _ |>.eq]

theorem row_reconstruction (G R : M K) (e : Fin 2) (c : Fin 4 → K) :
    rowData (∑ l : Fin 4,c l • (G^(2*l.val+e.val)*R)) e=
      (rowBasis G R e).mulVec c := by
  funext i
  simp only [rowData,rowBasis,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

/-- Four coefficients determined by the selected row are enough
once actual commutation, grading and cyclicity have been proved. -/
theorem recover (G R Ri A : M K) (e : Fin 2)
    (hG : Graded 1 G) (hR : Graded 0 R)
    (hA : Graded e.val A) (hRi : R*Ri=1) (hRi' : Ri*R=1)
    (hcyc : IsUnit (krylov G)) (hc : Commute G (A*Ri))
    (c : Fin 4 → K) (hrow : (rowBasis G R e).mulVec c=rowData A e) :
    A=∑ l : Fin 4,c l • (G^(2*l.val+e.val)*R) := by
  let B : M K := ∑ l : Fin 4,c l • (G^(2*l.val+e.val)*R)
  have hb : Graded e.val B :=
    graded_sum Finset.univ _ (fun l _ => graded_smul (graded_basis G R hG hR e l) (c l))
  have hz : rowData (A-B) e=0 := by
    funext i
    have hh := congrFun ((row_reconstruction G R e c).trans hrow) i
    change rowData B e i=rowData A e i at hh
    change rowData A e i-rowData B e i=0
    exact sub_eq_zero.mpr hh.symm
  have hr (j : I) : A 0 j=B 0 j :=
    sub_eq_zero.mp (row_zero_of_grade (A-B) e (graded_sub hA hb) hz j)
  exact eq_of_cyclic_row G R Ri A B hRi' hRi hcyc hc
    (power_normalized_commutes G R Ri hRi e c) hr

end Algebra

end Brent.Paper2.Residual.RelativeSpectralCoordinates
