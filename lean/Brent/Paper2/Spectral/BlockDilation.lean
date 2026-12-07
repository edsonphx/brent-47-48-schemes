import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-! Universal block-dilation identities used in the nine spectral reference
groups. Entries may themselves be matrices over a local ring. There is no
rank or characteristic hypothesis in the free ring calculations. -/
namespace Brent.Paper2.Spectral

def bracket {A : Type*} [Ring A] (a b : A) : A := a*b-b*a

section Blocks
variable {A : Type*} [Ring A]

def block (a b c d : A) : Matrix (Fin 2) (Fin 2) A := !![a,b;c,d]

@[simp] theorem block_mul (a b c d e f g h : A) :
    block a b c d * block e f g h =
      block (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,Matrix.mul_apply,Fin.sum_univ_two]

@[simp] theorem block_one : block (1 : A) 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,Matrix.one_apply]

def frame (u : A) : Matrix (Fin 2) (Fin 2) A := block u 1 (1-u) (-1)
def frameInv (u : A) : Matrix (Fin 2) (Fin 2) A := block 1 1 (1-u) (-u)

theorem frameInv_frame (u : A) : frameInv u * frame u = 1 := by
  rw [frameInv,frame,block_mul,← block_one]
  congr 1 <;> noncomm_ring

theorem frame_frameInv (u : A) : frame u * frameInv u = 1 := by
  rw [frame,frameInv,block_mul,← block_one]
  congr 1 <;> noncomm_ring

def diag (f g : A) : Matrix (Fin 2) (Fin 2) A := block f 0 0 g

def normFrame (u : A) (b : Aˣ) : Matrix (Fin 2) (Fin 2) A :=
  frame u * diag 1 (↑(b⁻¹) : A)
def normFrameInv (u : A) (b : Aˣ) : Matrix (Fin 2) (Fin 2) A :=
  diag 1 (↑b : A) * frameInv u

theorem normFrame_normFrameInv (u : A) (b : Aˣ) :
    normFrame u b * normFrameInv u b = 1 := by
  unfold normFrame normFrameInv
  have h : diag (1 : A) (↑(b⁻¹) : A) * diag 1 (↑b : A) = 1 := by
    simp [diag,block_mul]
  calc
    _ = frame u * (diag 1 (↑(b⁻¹) : A) * diag 1 (↑b : A)) * frameInv u := by noncomm_ring
    _ = 1 := by rw [h,mul_one,frame_frameInv]

theorem normFrameInv_normFrame (u : A) (b : Aˣ) :
    normFrameInv u b * normFrame u b = 1 := by
  unfold normFrame normFrameInv
  have h : diag (1 : A) (↑b : A) * diag 1 (↑(b⁻¹) : A) = 1 := by
    simp [diag,block_mul]
  calc
    _ = diag 1 (↑b : A) * (frameInv u * frame u) * diag 1 (↑(b⁻¹) : A) := by noncomm_ring
    _ = 1 := by rw [frameInv_frame,mul_one,h]

def dilation (u : A) (b : Aˣ) (f g : A) : Matrix (Fin 2) (Fin 2) A :=
  normFrameInv u b * diag f g * normFrame u b

def total (u f g : A) : A := f*u + g*(1-u)
def topRight (b : Aˣ) (f g : A) : A := (f-g) * ↑b⁻¹
def bottomLeft (u : A) (b : Aˣ) (f g : A) : A :=
  (↑b : A) * ((1-u)*f*u-u*g*(1-u))
def bottomRight (u : A) (b : Aˣ) (f g : A) : A :=
  (↑b : A) * ((1-u)*f+u*g) * ↑b⁻¹

theorem dilation_formula (u : A) (b : Aˣ) (f g : A) :
    dilation u b f g = block (total u f g) (topRight b f g)
      (bottomLeft u b f g) (bottomRight u b f g) := by
  simp only [dilation,normFrameInv,normFrame,diag,frame,frameInv,block_mul,
    total,topRight,bottomLeft,bottomRight]
  congr 1 <;> noncomm_ring

theorem dilation_commute (u : A) (b : Aˣ) {f₁ f₂ g₁ g₂ : A}
    (hf : Commute f₁ f₂) (hg : Commute g₁ g₂) :
    Commute (dilation u b f₁ g₁) (dilation u b f₂ g₂) := by
  have hdiag : diag f₁ g₁ * diag f₂ g₂ = diag f₂ g₂ * diag f₁ g₁ := by
    simp [diag,block_mul,hf.eq,hg.eq]
  show dilation u b f₁ g₁ * dilation u b f₂ g₂ =
    dilation u b f₂ g₂ * dilation u b f₁ g₁
  unfold dilation
  calc
    _ = normFrameInv u b * diag f₁ g₁ * (normFrame u b * normFrameInv u b) *
      diag f₂ g₂ * normFrame u b := by noncomm_ring
    _ = normFrameInv u b * (diag f₁ g₁ * diag f₂ g₂) * normFrame u b := by
      simp only [normFrame_normFrameInv, mul_one, mul_assoc]
    _ = normFrameInv u b * (diag f₂ g₂ * diag f₁ g₁) * normFrame u b := by rw [hdiag]
    _ = normFrameInv u b * diag f₂ g₂ * (normFrame u b * normFrameInv u b) *
      diag f₁ g₁ * normFrame u b := by
        simp only [normFrame_normFrameInv, mul_one, mul_assoc]
    _ = _ := by noncomm_ring

/-- Eliminate the two unneeded lower-left and lower-right blocks.
The six equations are exactly the upper-left/right entries of the three
pairwise commutations of blocks with upper-right blocks X, 1, Z. -/
theorem eliminate_blocks (a b c X Z C D C₁ C₃ D₁ D₃ : A)
    (h12 : bracket a b + X*C-C₁ = 0)
    (h23 : bracket b c+C₃-Z*C = 0)
    (h13 : bracket a c+X*C₃-Z*C₁ = 0)
    (k12 : a+X*D-b*X-D₁ = 0)
    (k23 : b*Z+D₃-c-Z*D = 0)
    (k13 : a*Z+X*D₃-c*X-Z*D₁ = 0) :
    bracket a c + bracket X Z*C-X*bracket b c+Z*bracket b a = 0 ∧
    bracket a Z+bracket X c+bracket X Z*D+Z*b*X-X*b*Z = 0 := by
  have hc₁ : C₁ = bracket a b+X*C := by
    exact (sub_eq_zero.mp h12).symm
  have hc₃ : C₃ = Z*C-bracket b c := by
    calc
      C₃ = (bracket b c+C₃-Z*C)+(Z*C-bracket b c) := by noncomm_ring
      _ = _ := by rw [h23,zero_add]
  have hd₁ : D₁ = a+X*D-b*X := (sub_eq_zero.mp k12).symm
  have hd₃ : D₃ = c+Z*D-b*Z := by
    calc
      D₃ = (b*Z+D₃-c-Z*D)+(c+Z*D-b*Z) := by noncomm_ring
      _ = _ := by rw [k23,zero_add]
  constructor
  · calc
      _ = bracket a c+X*C₃-Z*C₁ := by rw [hc₁,hc₃]; unfold bracket; noncomm_ring
      _ = 0 := h13
  · calc
      _ = a*Z+X*D₃-c*X-Z*D₁ := by rw [hd₁,hd₃]; unfold bracket; noncomm_ring
      _ = 0 := k13

theorem equations_of_commuting_blocks (a b c X Z C D C₁ C₃ D₁ D₃ : A)
    (h12 : Commute (block a X C₁ D₁) (block b 1 C D))
    (h23 : Commute (block b 1 C D) (block c Z C₃ D₃))
    (h13 : Commute (block a X C₁ D₁) (block c Z C₃ D₃)) :
    bracket a c+bracket X Z*C-X*bracket b c+Z*bracket b a = 0 ∧
    bracket a Z+bracket X c+bracket X Z*D+Z*b*X-X*b*Z = 0 := by
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h12.eq
  have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h23.eq
  have h₃ := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h13.eq
  have k₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 1) h12.eq
  have k₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 1) h23.eq
  have k₃ := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 1) h13.eq
  simp [block_mul,block] at h₁ h₂ h₃ k₁ k₂ k₃
  apply eliminate_blocks a b c X Z C D C₁ C₃ D₁ D₃
  · calc
      _ = (a*b+X*C)-(b*a+C₁) := by unfold bracket; noncomm_ring
      _ = 0 := sub_eq_zero.mpr h₁
  · calc
      _ = (b*c+C₃)-(c*b+Z*C) := by unfold bracket; noncomm_ring
      _ = 0 := sub_eq_zero.mpr h₂
  · calc
      _ = (a*c+X*C₃)-(c*a+Z*C₁) := by unfold bracket; noncomm_ring
      _ = 0 := sub_eq_zero.mpr h₃
  · calc
      _ = (a+X*D)-(b*X+D₁) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr k₁
  · calc
      _ = (b*Z+D₃)-(c+Z*D) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr k₂
  · calc
      _ = (a*Z+X*D₃)-(c*X+Z*D₁) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr k₃

/-- The universal identities of the actual normalized total. -/
theorem normalized_total_identities (u : A) (b₂ : Aˣ)
    (f₁ f₂ f₃ g₁ g₂ g₃ : A)
    (hb₂ : f₂-g₂ = (b₂ : A))
    (hf12 : Commute f₁ f₂) (hf23 : Commute f₂ f₃) (hf13 : Commute f₁ f₃)
    (hg12 : Commute g₁ g₂) (hg23 : Commute g₂ g₃) (hg13 : Commute g₁ g₃) :
    let a := total u f₁ g₁
    let b := total u f₂ g₂
    let c := total u f₃ g₃
    let X := topRight b₂ f₁ g₁
    let Z := topRight b₂ f₃ g₃
    let C := bottomLeft u b₂ f₂ g₂
    let D := bottomRight u b₂ f₂ g₂
    bracket a c+bracket X Z*C-X*bracket b c+Z*bracket b a = 0 ∧
    bracket a Z+bracket X c+bracket X Z*D+Z*b*X-X*b*Z = 0 := by
  have h₂ : topRight b₂ f₂ g₂ = 1 := by simp [topRight,hb₂]
  have h12 := dilation_commute u b₂ hf12 hg12
  have h23 := dilation_commute u b₂ hf23 hg23
  have h13 := dilation_commute u b₂ hf13 hg13
  rw [dilation_formula,dilation_formula,h₂] at h12
  rw [dilation_formula,dilation_formula,h₂] at h23
  rw [dilation_formula,dilation_formula] at h13
  exact equations_of_commuting_blocks _ _ _ _ _ _ _ _ _ _ _ h12 h23 h13

end Blocks
end Brent.Paper2.Spectral
