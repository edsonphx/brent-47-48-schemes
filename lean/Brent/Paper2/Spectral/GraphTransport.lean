import Brent.Paper2.Spectral.BlockDilation
import Brent.Paper2.Spectral.InvariantGraph

/-! The actual Grassmann chart operation: a block frame acts on
graphs by a fractional-linear transformation. Invariance and the
inverse chart hold over any ring, including formal series and their
Artin quotients. -/
namespace Brent.Paper2.Spectral.GraphTransport
variable {A : Type*} [Ring A]
abbrev B := Matrix (Fin 2) (Fin 2) A

def col (t : A) : (B (A:=A)) := block 1 0 t 0
def top (P : (B (A:=A))) (t : A) : A := P 0 0+P 0 1*t
def bottom (P : (B (A:=A))) (t : A) : A := P 1 0+P 1 1*t
def invariant (P : (B (A:=A))) (t : A) : Prop :=
  bottom P t=t*top P t

theorem block_eta (P : (B (A:=A))) : block (P 0 0) (P 0 1) (P 1 0) (P 1 1)=P := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem frame_col (P : (B (A:=A))) (t : A) :
    P*col t=block (top P t) 0 (bottom P t) 0 := by
  calc
    P * col t = block (P 0 0) (P 0 1) (P 1 0) (P 1 1) * col t :=
      congrArg (fun M : B (A:=A) => M * col t) (block_eta P).symm
    _ = _ := by simp only [col,top,bottom,block_mul,mul_one,mul_zero,zero_mul,add_zero]

theorem col_diag (t d : A) :
    col t*diag d d=block d 0 (t*d) 0 := by
  simp only [col,diag,block_mul,one_mul,mul_zero,zero_mul,add_zero,zero_add]

theorem diag_col (t d : A) (h : Commute d t) :
    diag d d*col t=col t*diag d d := by
  rw [col_diag]
  simp only [col,diag,block_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add,h.eq]

theorem inv_iff_col (P : (B (A:=A))) (t : A) :
    invariant P t ↔ P*col t=col t*diag (top P t) (top P t) := by
  rw [frame_col,col_diag]
  constructor
  · intro h
    rw [show bottom P t=t*top P t from h]
  · intro h
    simpa [invariant,block] using congrArg (fun M : B (A:=A) => M 1 0) h

/-- A moving graph after changing the full sixteen-dimensional
frame. The upper block is a unit on the graph chart. -/
def transform (P : (B (A:=A))) (t : A) (u : Aˣ) : A := bottom P t*(↑u⁻¹ : A)

theorem transform_mul (P : (B (A:=A))) (t : A) (u : Aˣ)
    (hu : top P t=(u : A)) : transform P t u*top P t=bottom P t := by
  rw [transform,hu,mul_assoc,Units.inv_mul,mul_one]

theorem transform_col (P : (B (A:=A))) (t : A) (u : Aˣ)
    (hu : top P t=(u : A)) :
    P*col t=col (transform P t u)*diag (u : A) (u : A) := by
  rw [frame_col,col_diag,hu]
  simp [transform,mul_assoc]

theorem transform_invariant (S P : (B (A:=A))) (t d : A) (u : Aˣ)
    (hu : top P t=(u : A))
    (hS : S*P=P*diag d d) (ht : Commute d t) :
    invariant S (transform P t u) := by
  let T := transform P t u
  have hcol : P*col t=col T*diag (u : A) (u : A) := transform_col P t u hu
  have h : S*(col T*diag (u : A) (u : A))=
      (col T*diag (u : A) (u : A))*diag d d := by
    rw [← hcol,← mul_assoc,hS,mul_assoc,diag_col _ _ ht,← mul_assoc]
  rw [← mul_assoc,frame_col S T,col_diag] at h
  have h₀ := congrArg (fun M : (B (A:=A)) => M 0 0) h
  have h₁ := congrArg (fun M : (B (A:=A)) => M 1 0) h
  simp only [diag,block_mul,mul_zero,zero_mul,add_zero,zero_add,block,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] at h₀ h₁
  change bottom S T=T*top S T
  have hh : (bottom S T)*(u : A)=(T*top S T)*(u : A) := by
    rw [mul_assoc,h₀,← mul_assoc]
    exact h₁
  have hc := congrArg (fun x : A => x*(↑u⁻¹ : A)) hh
  simpa [mul_assoc] using hc

/-- The inverse fractional-linear map recovers the original graph.
In particular no tangent dimension is inferred from a point count. -/
theorem inverse_chart (P Q : (B (A:=A))) (t : A) (u : Aˣ)
    (hu : top P t=(u : A)) (hQP : Q*P=1) :
    let T := transform P t u
    top Q T=(↑u⁻¹ : A) ∧ bottom Q T=t*(↑u⁻¹ : A) := by
  let T := transform P t u
  have hcol : P*col t=col T*diag (u : A) (u : A) := transform_col P t u hu
  have h : (Q*col T)*diag (u : A) (u : A)=col t := by
    rw [mul_assoc,← hcol,← mul_assoc,hQP,one_mul]
  rw [frame_col] at h
  have h₀ := congrArg (fun M : (B (A:=A)) => M 0 0) h
  have h₁ := congrArg (fun M : (B (A:=A)) => M 1 0) h
  simp [diag,block_mul,col,block] at h₀ h₁
  constructor
  · have hh := congrArg (fun x : A => x*(↑u⁻¹ : A)) h₀
    simpa [mul_assoc] using hh
  · have hh := congrArg (fun x : A => x*(↑u⁻¹ : A)) h₁
    simpa [mul_assoc] using hh

theorem inverse_chart_recover (P Q : (B (A:=A))) (t : A) (u : Aˣ)
    (hu : top P t=(u : A)) (hQP : Q*P=1) :
    transform Q (transform P t u) u⁻¹=t := by
  obtain ⟨_,hb⟩ := inverse_chart P Q t u hu hQP
  simp [transform,hb,mul_assoc]

end Brent.Paper2.Spectral.GraphTransport
