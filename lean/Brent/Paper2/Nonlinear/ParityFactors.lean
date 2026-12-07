import Brent.Paper2.Nonlinear.ParityA0
import Brent.Paper2.Nonlinear.ParityA1
import Brent.Paper2.Nonlinear.ParityB0
import Brent.Paper2.Nonlinear.ParityB1
import Brent.Paper2.Nonlinear.ParityC0
import Brent.Paper2.Nonlinear.ParityC1

namespace Brent.Paper2.Nonlinear.OriginalFrames
open scoped BigOperators
variable {K : Type*} [Field K]

def parityA (v : Moduli K) (g : Fin 2) : Matrix (Fin 8) (Fin 4) K :=
  if g=0 then parityA0 v else parityA1 v
def parityB (v : Moduli K) (g : Fin 2) : M (K := K) :=
  if g=0 then parityB0 v else parityB1 v
def parityC (v : Moduli K) (g : Fin 2) : M (K := K) :=
  if g=0 then parityC0 v else parityC1 v
def parityFactor (v : Moduli K) (g : Fin 2) (s : Fin 8) (m : Fin 3) (i : Fin 8) : K :=
  if m=0 then
    if i.val/4=g.val then parityA v g s (Fin.ofNat 4 i.val) else 0
  else if m=1 then parityB v g s i else parityC v g s i

def orderedFactor (v : Moduli K) (g : Fin 2) (s : Fin 8) (m : Fin 3) (i : Fin 8) : K :=
  ∑ j : Fin 8,frame v m i j*parityFactor v g s m j

structure UnitOpen (v : Moduli K) : Prop where
  a : v.a≠0
  a2 : v.a-2≠0
  b : v.b≠0
  c : v.c≠0
  r : v.r≠0
  q : v.q≠0
  d : d v≠0
  e : e v≠0
  n : n v≠0

theorem sectionBase_reduced [CharZero K] (v : Moduli K) (u : UnitOpen v) :
    sectionBase v=![n v/(d v*e v),v.a,v.b,v.c,-d v/(v.b*v.r^2)] := by
  have h₁ : v.a+v.b*((2*v.b-v.a)/(v.b*v.r^2))=e v/v.r^2 := by
    unfold e
    field_simp [u.b,u.r]
    ring
  ext i
  fin_cases i
  · simp only [sectionBase,Matrix.cons_val_zero]
    rw [h₁, show (2*v.b-v.a)/(v.b*v.r^2) = -d v/(v.b*v.r^2) by unfold d; ring]
    unfold n
    field_simp [u.b,u.r,u.d,u.e] <;> ring
  · rfl
  · rfl
  · rfl
  · simp [sectionBase,d] <;> ring

/-- Tensor entries of the two parity aggregates, before applying
the original factor frames. -/
def pencil (v : Moduli K) (g : Fin 2) (h : Fin 4) : M (K := K) :=
  fun i j => ∑ s : Fin 8,parityA v g s h*parityB v g s i*parityC v g s j

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_0_0 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(0 : Fin 4).val/2) :
    pencil v 0 0 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_0_1 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(1 : Fin 4).val/2) :
    pencil v 0 1 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_0_2 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(2 : Fin 4).val/2) :
    pencil v 0 2 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_0_3 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(3 : Fin 4).val/2) :
    pencil v 0 3 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_1_0 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(0 : Fin 4).val/2) :
    pencil v 1 0 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_1_1 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(1 : Fin 4).val/2) :
    pencil v 1 1 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_1_2 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(2 : Fin 4).val/2) :
    pencil v 1 2 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem pencil_support_1_3 [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠(3 : Fin 4).val/2) :
    pencil v 1 3 i j=0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [pencil,parityA,parityB,parityC,parityA0,parityA1,
      parityB0,parityB1,parityC0,parityC1,Fin.sum_univ_succ] <;> ring

theorem pencil_support [CharZero K] (v : Moduli K) (u : UnitOpen v)
    (g : Fin 2) (h : Fin 4) (i j : Fin 8)
    (hgrade : (i.val/4+j.val/4)%2≠h.val/2) :
    pencil v g h i j=0 := by
  fin_cases g <;> fin_cases h
  · exact pencil_support_0_0 v u i j hgrade
  · exact pencil_support_0_1 v u i j hgrade
  · exact pencil_support_0_2 v u i j hgrade
  · exact pencil_support_0_3 v u i j hgrade
  · exact pencil_support_1_0 v u i j hgrade
  · exact pencil_support_1_1 v u i j hgrade
  · exact pencil_support_1_2 v u i j hgrade
  · exact pencil_support_1_3 v u i j hgrade

end Brent.Paper2.Nonlinear.OriginalFrames
