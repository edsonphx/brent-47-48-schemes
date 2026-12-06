import Brent.Paper2.Residual.RelativeTransport
import Brent.Paper2.Residual.RelativeReceivingRoot
import Brent.Paper2.Residual.RelativeAggregateRegular
import Brent.Paper2.Geometry.AbsoluteAggregates

/-! Undo the actual reference graph transformation before taking the
absolute image. The identity holds over the coefficient field, not just
on a finite jet. The physical common-gauged image below is distinct from
the final raw-coordinate image until the parity-frame descent is applied. -/
namespace Brent.Paper2.Geometry.AbsoluteGraphDescent
open scoped BigOperators
open Residual RelativeFrame RelativeTransport Nonlinear

section Ring
variable {R : Type*} [CommRing R]

def unchange (T : Full (R:=R)) : Full (R:=R) :=
  fun i j => if i=6 then T 6 j-3*T 7 j else T i j

theorem unchange_change (T : Full (R:=R)) : unchange (change T)=T := by
  ext i j
  by_cases h : i=6
  · subst i
    simp [unchange,change_entry]
  · simp [unchange,change_entry,h]

theorem change_unchange (T : Full (R:=R)) : change (unchange T)=T := by
  ext i j
  by_cases h : i=6
  · subst i
    simp [unchange,change_entry]
  · simp [unchange,change_entry,h]

def firstHalf (T : Full (R:=R)) : Half (R:=R) := fun i j => T (lo i) j
def secondHalf (T : Full (R:=R)) : Half (R:=R) := fun i j => T (hi i) j

theorem first_stack (a b : Half (R:=R)) : firstHalf (stack a b)=a := by
  ext i j
  fin_cases i <;> rfl

theorem second_stack (a b : Half (R:=R)) : secondHalf (stack a b)=b := by
  ext i j
  fin_cases i <;> rfl

theorem stack_first_second (a : Full (R:=R)) : stack (firstHalf a) (secondHalf a)=a := by
  ext i j
  fin_cases i <;> rfl

def undo (P : M (K:=R)) (B : (M (K:=R))ˣ) (T : Full (R:=R)) : Full (R:=R) :=
  stack (top 0 P B (firstHalf T) (secondHalf T))
    (bottom 1 B (secondHalf T))

def redo (P : M (K:=R)) (B : (M (K:=R))ˣ) (T : Full (R:=R)) : Full (R:=R) :=
  stack (top P 0 1 (firstHalf T) (secondHalf T))
    (bottom (B : M (K:=R)) 1 (secondHalf T))

theorem redo_undo (P : M (K:=R)) (B : (M (K:=R))ˣ) (T : Full (R:=R)) :
    redo P B (undo P B T)=T := by
  unfold redo undo
  rw [first_stack,second_stack,second_stack]
  rw [← show ((1 : (M (K:=R))ˣ) : M (K:=R))=1 from rfl]
  rw [inverse_upper 0 P 1 B,inverse_lower 1 B,stack_first_second]

theorem undo_redo (P : M (K:=R)) (B : (M (K:=R))ˣ) (T : Full (R:=R)) :
    undo P B (redo P B T)=T := by
  unfold redo undo
  rw [first_stack,second_stack,second_stack]
  rw [← show ((1 : (M (K:=R))ˣ) : M (K:=R))=1 from rfl]
  rw [inverse_upper P 0 B 1,inverse_lower B 1,stack_first_second]

theorem undo_transport (Pβ Pγ : M (K:=R)) (Bβ Bγ : (M (K:=R))ˣ)
    (t b : Half (R:=R)) :
    undo Pβ Bβ (stack (top Pβ Pγ Bγ t b)
      (bottom (Bβ : M (K:=R)) Bγ b))=undo Pγ Bγ (stack t b) := by
  unfold undo
  simp only [first_stack,second_stack]
  have hb : bottom 1 Bβ (bottom (Bβ : M (K:=R)) Bγ b)=bottom 1 Bγ b := by
    unfold bottom lowerRight
    simp only [Matrix.one_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑Bβ⁻¹ : M (K:=R)) (Bβ : M (K:=R)),
      Units.inv_mul,Matrix.one_mul]
  rw [hb]
  congr 1
  unfold top upperRight bottom lowerRight
  simp only [sub_zero,zero_sub,Matrix.one_mul]
  have h : (Pβ*(↑Bβ⁻¹ : M (K:=R)))*((Bβ : M (K:=R))*(↑Bγ⁻¹ : M (K:=R))*b)
      = Pβ*(↑Bγ⁻¹ : M (K:=R))*b := by
    calc
      _ = Pβ*(((↑Bβ⁻¹ : M (K:=R))*(Bβ : M (K:=R)))*((↑Bγ⁻¹ : M (K:=R))*b)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Units.inv_mul,Matrix.one_mul,Matrix.mul_assoc]
  rw [h,sub_mul,Matrix.sub_mul]
  abel

end Ring

section Physical
variable {K : Type*} [Field K] [DecidableEq K]

def physical (b : Receiving.GraphBase K) (B : (M (K:=K))ˣ)
    (T : Full (R:=K)) : Full (R:=K) :=
  undo (graphMatrix b) B (unchange T)

/-- Reference independence for every entry of both physical tensors. -/
theorem physical_transport (β : Receiving.GraphBase K)
    (s : Receiving.Source K) (v : Receiving.Input K)
    (f : FrameData β s.base) (Bβ : (M (K:=K))ˣ)
    (hβ : (Bβ : M (K:=K))=lowerGraph β) (g : Fin 2) :
    physical β Bβ (transported β s v f g)=
      undo (graphMatrix s.base) f.movingUnit (full (Receiving.aggregate s v g)) := by
  unfold physical transported
  dsimp only
  rw [unchange_change,← hβ,undo_transport,stack_halves]

end Physical

end Brent.Paper2.Geometry.AbsoluteGraphDescent
