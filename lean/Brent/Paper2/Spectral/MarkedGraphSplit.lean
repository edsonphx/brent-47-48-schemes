import Brent.Paper2.Spectral.InvariantProjectors
import Brent.Paper2.Spectral.GraphComplement

/-! A concrete splitting of a complete marked graph-preserving
projector family. Both diagonal families are complete and orthogonal.
The frame sends the zero graph to the original marked graph. -/
namespace Brent.Paper2.Spectral.MarkedGraphSplit
open scoped BigOperators
open GraphTransport GraphComplement
variable {A L : Type*} [Ring A] [Fintype L] [DecidableEq L]

def upper (p : L → B (A:=A)) (t : A) (l : L) := top (p l) t
def off (p : L → B (A:=A)) (l : L) := p l 0 1
def lower (p : L → B (A:=A)) (t : A) (l : L) := p l 1 1-t*p l 0 1
def tri (p : L → B (A:=A)) (t : A) (l : L) :=
  unshear t*p l*shear t

theorem tri_shape (p : L → B (A:=A)) (t : A)
    (h : ∀ l, invariant (p l) t) (l : L) :
    tri p t l=block (upper p t l) (off p l) 0 (lower p t l) :=
  shear_triangular (p l) t (h l)

theorem tri_orthogonal (p : L → B (A:=A)) (t : A)
    (hp : ∀ i j, p i*p j=if i=j then p i else 0) (i j : L) :
    tri p t i*tri p t j=if i=j then tri p t i else 0 := by
  unfold tri
  calc
    _ = unshear t*p i*(shear t*unshear t)*p j*shear t := by noncomm_ring
    _ = unshear t*(p i*p j)*shear t := by
      rw [shear_unshear,mul_one,mul_assoc]
    _ = _ := by rw [hp]; split <;> simp

theorem tri_complete (p : L → B (A:=A)) (t : A)
    (hc : ∑ l, p l=1) : ∑ l, tri p t l=1 := by
  simp only [tri,← Finset.sum_mul,← Finset.mul_sum,hc,mul_one,
    unshear_shear]

theorem diagonal_orthogonal (p : L → B (A:=A)) (t : A)
    (hp : ∀ i j, p i*p j=if i=j then p i else 0)
    (ht : ∀ l, invariant (p l) t) :
    (∀ i j, upper p t i*upper p t j=if i=j then upper p t i else 0) ∧
    (∀ i j, lower p t i*lower p t j=if i=j then lower p t i else 0) := by
  constructor
  · intro i j
    have h := tri_orthogonal p t hp i j
    by_cases hij : i=j
    · rw [if_pos hij,tri_shape p t ht,tri_shape p t ht,block_mul] at h
      have hh := congrArg (fun m : B (A:=A) => m 0 0) h
      simpa [block,hij] using hh
    · rw [if_neg hij,tri_shape p t ht,tri_shape p t ht,block_mul] at h
      have hh := congrArg (fun m : B (A:=A) => m 0 0) h
      simpa [block,hij] using hh
  · intro i j
    have h := tri_orthogonal p t hp i j
    by_cases hij : i=j
    · rw [if_pos hij,tri_shape p t ht,tri_shape p t ht,block_mul] at h
      have hh := congrArg (fun m : B (A:=A) => m 1 1) h
      simpa [block,hij] using hh
    · rw [if_neg hij,tri_shape p t ht,tri_shape p t ht,block_mul] at h
      have hh := congrArg (fun m : B (A:=A) => m 1 1) h
      simpa [block,hij] using hh

theorem diagonal_complete (p : L → B (A:=A)) (t : A)
    (hc : ∑ l, p l=1) (ht : ∀ l, invariant (p l) t) :
    (∑ l, upper p t l)=1 ∧ (∑ l, lower p t l)=1 := by
  have h := tri_complete p t hc
  simp_rw [tri_shape p t ht] at h
  constructor
  · have hh := congrArg (fun m : B (A:=A) => m 0 0) h
    simpa [Matrix.sum_apply,block,Matrix.one_apply] using hh
  · have hh := congrArg (fun m : B (A:=A) => m 1 1) h
    simpa [Matrix.sum_apply,block,Matrix.one_apply] using hh

def frame (p : L → B (A:=A)) (t : A) :=
  shear t*splitFrame (offset (upper p t) (off p))
def inverse (p : L → B (A:=A)) (t : A) :=
  splitInverse (offset (upper p t) (off p))*unshear t

theorem inverse_frame (p : L → B (A:=A)) (t : A) :
    inverse p t*frame p t=1 := by
  unfold inverse frame
  calc
    _ = splitInverse (offset (upper p t) (off p))*
      (unshear t*shear t)*splitFrame (offset (upper p t) (off p)) := by noncomm_ring
    _ = 1 := by rw [unshear_shear,mul_one,split_left]

theorem frame_inverse (p : L → B (A:=A)) (t : A) :
    frame p t*inverse p t=1 := by
  unfold inverse frame
  calc
    _ = shear t*(splitFrame (offset (upper p t) (off p))*
      splitInverse (offset (upper p t) (off p)))*unshear t := by noncomm_ring
    _ = 1 := by rw [split_right,mul_one,shear_unshear]

theorem frame_zero_top (p : L → B (A:=A)) (t : A) :
    top (frame p t) 0=1 := by simp [frame,shear,splitFrame,block_mul,top,block]

theorem frame_zero_bottom (p : L → B (A:=A)) (t : A) :
    bottom (frame p t) 0=t := by simp [frame,shear,splitFrame,block_mul,bottom,block]

theorem frame_intertwines (p : L → B (A:=A)) (t : A)
    (hp : ∀ i j, p i*p j=if i=j then p i else 0)
    (hc : ∑ l, p l=1) (ht : ∀ l, invariant (p l) t) (l : L) :
    p l*frame p t=frame p t*diag (upper p t l) (lower p t l) := by
  let a := upper p t
  let b := off p
  let d := lower p t
  have horth : ∀ i j,
      block (a i) (b i) 0 (d i)*block (a j) (b j) 0 (d j)=
        if i=j then block (a i) (b i) 0 (d i) else 0 := by
    intro i j
    simpa only [a,b,d,← tri_shape p t ht] using tri_orthogonal p t hp i j
  have ha := (diagonal_orthogonal p t hp ht).1
  have hs := (diagonal_complete p t hc ht).1
  have hsplit := split_projector a b d horth
    (fun i => by simpa using ha i i) hs l
  rw [← tri_shape p t ht] at hsplit
  have h := congrArg (fun m : B (A:=A) => shear t*m) hsplit
  unfold tri at h
  calc
    _ = shear t*((unshear t*p l*shear t)*splitFrame (offset a b)) := by
      unfold frame
      change _ = _
      rw [← mul_assoc,← mul_assoc,shear_unshear,one_mul]
      noncomm_ring
    _ = _ := by
      rw [h]
      unfold frame
      noncomm_ring

end Brent.Paper2.Spectral.MarkedGraphSplit
