import Brent.Paper2.Nonlinear.BoundaryCentralizerRank
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A quadratic-boundary norm certificate. The two modular roots
are used only to certify invertibility of the rank minor at EVERY
root over the generic field. No rational splitting assumption on
the characteristic-zero boundary quadratic is necessary. -/
namespace Brent.Paper2.Nonlinear.BoundaryQuadraticRankTransfer
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]

def quad (s t : R) : Polynomial R := X^2+C s*X+C t

/-- Reduce powers by the actual monic quadratic, over the original
coefficient ring, with the quotient retained as an exact identity. -/
theorem pow_reduce (s t : R) (n : Nat) :
    ∃ a b : R, ∃ H : Polynomial R,
      (X : Polynomial R)^n=C a+C b*X+quad s t*H := by
  induction n with
  | zero => exact ⟨1,0,0,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,H,h⟩ := ih
    refine ⟨-b*t,a-b*s,H*X+C b,?_⟩
    rw [pow_succ,h]
    simp only [quad,map_add,map_sub,map_mul,map_neg]
    ring

theorem reduce (s t : R) (P : Polynomial R) :
    ∃ a b : R, ∃ H : Polynomial R,
      P=C a+C b*X+quad s t*H := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨a,b,H,h⟩ := hP
    obtain ⟨c,d,G,h'⟩ := hQ
    refine ⟨a+c,b+d,H+G,?_⟩
    rw [h,h']
    simp only [map_add]
    ring
  | monomial n r =>
    obtain ⟨a,b,H,h⟩ := pow_reduce s t n
    refine ⟨r*a,r*b,C r*H,?_⟩
    rw [← C_mul_X_pow_eq_monomial,h]
    simp only [map_mul]
    ring

theorem eval_reduce {K : Type*} [CommRing K] (f : R →+* K)
    (s t a b : R) (P H : Polynomial R) (x : K)
    (hP : P=C a+C b*X+quad s t*H)
    (hx : x^2+f s*x+f t=0) :
    P.eval₂ f x=f a+f b*x := by
  rw [hP]
  simp only [quad,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,hx,
    zero_mul,add_zero]

def norm (s t a b : R) : R := a^2-s*a*b+t*b^2

theorem norm_map {K : Type*} [CommRing K] (f : R →+* K)
    (s t a b : R) : f (norm s t a b)=norm (f s) (f t) (f a) (f b) := by
  simp [norm]

theorem norm_split {K : Type*} [CommRing K] (s t a b x y : K)
    (hs : x+y= -s) (ht : x*y=t) :
    norm s t a b=(a+b*x)*(a+b*y) := by
  unfold norm
  linear_combination -a*b*hs-b^2*ht

theorem root_other {K : Type*} [CommRing K] (s t x : K)
    (hx : x^2+s*x+t=0) :
    x*(-s-x)=t := by
  linear_combination -hx

/-- A nonzero norm implies nonvanishing at every root, not merely
at a single branch of a chosen quadratic extension. -/
theorem eval_nonzero_of_two_specializations
    {K F : Type*} [Field K] [Field F]
    (j : R →+* K) (f : R →+* F) (hj : Function.Injective j)
    (s t : R) (P : Polynomial R) (x y : F)
    (hs : x+y= -f s) (ht : x*y=f t)
    (hP : P.eval₂ f x≠0) (hQ : P.eval₂ f y≠0)
    (z : K) (hz : z^2+j s*z+j t=0) :
    P.eval₂ j z≠0 := by
  obtain ⟨a,b,H,he⟩ := reduce s t P
  have hx : x^2+f s*x+f t=0 := by
    linear_combination x*hs-ht
  have hy : y^2+f s*y+f t=0 := by
    linear_combination y*hs-ht
  have hnF : f (norm s t a b)≠0 := by
    rw [norm_map,norm_split _ _ _ _ x y hs ht,
      ← eval_reduce f s t a b P H x he hx,
      ← eval_reduce f s t a b P H y he hy]
    exact mul_ne_zero hP hQ
  have hnR : norm s t a b≠0 := by
    intro h
    exact hnF (by rw [h,map_zero])
  have hnK : j (norm s t a b)≠0 := by
    intro h
    apply hnR
    apply hj
    simpa using h
  have hp := eval_reduce j s t a b P H z he hz
  intro h
  apply hnK
  rw [norm_map,norm_split _ _ _ _ z (-j s-z)
    (by ring) (root_other _ _ _ hz),← hp,h,zero_mul]

open BoundaryCentralizerRank (minor)

abbrev Mat4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

/-- The actual normalized even reference product restricted to
the affine denominator line d=d0+d1*c. Its entries have degree
at most two, and no generic root is chosen in this construction. -/
def boundaryP (r u j0 j1 : Mat4 R) (d0 d1 : R) :
    Mat4 (Polynomial R) :=
  (r.map C+(C d0+C d1*X) • u.map C)*
    (j0.map C+X • j1.map C)

theorem boundaryP_eval {K : Type*} [CommRing K]
    (f : R →+* K) (r u j0 j1 : Mat4 R) (d0 d1 : R) (x : K) :
    (boundaryP r u j0 j1 d0 d1).map (eval₂RingHom f x)=
      (r.map f+(f d0+f d1*x) • u.map f)*
        (j0.map f+x • j1.map f) := by
  rw [boundaryP,Matrix.map_mul]
  congr 1 <;> ext i j <;>
    simp [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

def detP (a r u j0 j1 : Mat4 R) (d0 d1 : R) : Polynomial R :=
  (minor (a.map C) (boundaryP r u j0 j1 d0 d1)).det

theorem detP_eval {K : Type*} [CommRing K]
    (f : R →+* K) (a r u j0 j1 : Mat4 R) (d0 d1 : R) (x : K) :
    (detP a r u j0 j1 d0 d1).eval₂ f x=
      (minor (a.map f)
        ((r.map f+(f d0+f d1*x) • u.map f)*
          (j0.map f+x • j1.map f))).det := by
  change (eval₂RingHom f x) (minor (a.map C)
    (boundaryP r u j0 j1 d0 d1)).det=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,
    BoundaryCentralizerRank.minor_map,boundaryP_eval]
  congr 2
  ext i j
  simp [Matrix.map_apply]

/-- The selected rank-15 minor remains nonzero on the whole generic
boundary quadratic provided the two residue-field roots account for
that quadratic and both reconstructed minors are nonzero. -/
theorem boundary_minor_nonzero {K F : Type*} [Field K] [Field F]
    (j : R →+* K) (f : R →+* F) (hj : Function.Injective j)
    (s t : R) (a r u j0 j1 : Mat4 R) (d0 d1 : R)
    (x y : F) (hs : x+y= -f s) (ht : x*y=f t)
    (h₁ : (minor (a.map f)
      ((r.map f+(f d0+f d1*x) • u.map f)*
        (j0.map f+x • j1.map f))).det≠0)
    (h₂ : (minor (a.map f)
      ((r.map f+(f d0+f d1*y) • u.map f)*
        (j0.map f+y • j1.map f))).det≠0)
    (z : K) (hz : z^2+j s*z+j t=0) :
    (minor (a.map j)
      ((r.map j+(j d0+j d1*z) • u.map j)*
        (j0.map j+z • j1.map j))).det≠0 := by
  rw [← detP_eval j]
  apply eval_nonzero_of_two_specializations j f hj s t _ x y hs ht
  · rwa [detP_eval]
  · rwa [detP_eval]
  · exact hz

end Brent.Paper2.Nonlinear.BoundaryQuadraticRankTransfer
