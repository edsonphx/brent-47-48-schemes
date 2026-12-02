import Brent.Paper2.Spectral.MarkedGraphSplit
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Compute the dimension of the marked graph deformation space
without selecting eigenvectors. The projector on matrix entries
has trace sum_l tr(D_l) tr(A_l), hence rank sixteen when the
two complementary joint multiplicities are both two. -/
namespace Brent.Paper2.Spectral.IntertwinerDimension
open scoped BigOperators
open GraphComplement

variable {K I L : Type*} [Field K] [CharZero K]
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

abbrev M := Matrix I I K
abbrev V := I × I

def coefficient (a d : L → M (K:=K) (I:=I)) :
    Matrix (V (I:=I)) (V (I:=I)) K :=
  fun i j => ∑ l, d l i.1 j.1 * a l j.2 i.2

def flatten (x : M (K:=K) (I:=I)) : V (I:=I) → K :=
  fun i => x i.1 i.2

def unflatten (x : V (I:=I) → K) : M (K:=K) (I:=I) :=
  fun i j => x (i,j)

theorem flatten_unflatten (x : V (I:=I) → K) :
    flatten (unflatten x)=x := by funext i; cases i; rfl

theorem unflatten_flatten (x : M (K:=K) (I:=I)) :
    unflatten (flatten x)=x := rfl

theorem coefficient_action (a d : L → M (K:=K) (I:=I))
    (x : M (K:=K) (I:=I)) :
    (coefficient a d).mulVec (flatten x)=flatten (intertwiner a d x) := by
  classical
  funext i
  rcases i with ⟨i,j⟩
  simp only [coefficient,Matrix.mulVec,dotProduct,flatten,
    intertwiner,Matrix.sum_apply,Matrix.mul_apply,Finset.sum_mul,
    Finset.mul_sum,Fintype.sum_prod_type]
  calc
    _ = ∑ k : I, ∑ l : L, ∑ m : I,
        d l i k * a l m j * x k m := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Finset.sum_comm
    _ = ∑ l : L, ∑ k : I, ∑ m : I,
        d l i k * a l m j * x k m := by
      exact Finset.sum_comm
    _ = ∑ l : L, ∑ m : I, ∑ k : I,
        d l i k * a l m j * x k m := by
      apply Finset.sum_congr rfl
      intro l hl
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro k hk
      ring

theorem trace_coefficient (a d : L → M (K:=K) (I:=I)) :
    (coefficient a d).trace=∑ l, (d l).trace*(a l).trace := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,coefficient,Fintype.sum_prod_type]
  calc
    _ = ∑ i : I, ∑ l : L, ∑ j : I, d l i i * a l j j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ l : L, ∑ i : I, ∑ j : I, d l i i * a l j j := by
      exact Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum]

theorem projection_idempotent (a d : L → M (K:=K) (I:=I))
    (ha : ∀ i j, a i*a j=if i=j then a i else 0)
    (hd : ∀ i j, d i*d j=if i=j then d i else 0)
    (hc : ∑ i, d i=1) :
    IsIdempotentElem (coefficient a d).mulVecLin := by
  change (coefficient a d).mulVecLin*(coefficient a d).mulVecLin=
    (coefficient a d).mulVecLin
  apply LinearMap.ext
  intro x
  change (coefficient a d).mulVec ((coefficient a d).mulVec x)=
    (coefficient a d).mulVec x
  rw [← flatten_unflatten x,coefficient_action,coefficient_action]
  have hr := intertwiner_retract a d (fun i => by simpa using hd i i)
    hc (intertwiner a d (unflatten x))
    (intertwiner_relation a d ha hd (unflatten x))
  rw [hr]

theorem range_dimension (a d : L → M (K:=K) (I:=I))
    (ha : ∀ i j, a i*a j=if i=j then a i else 0)
    (hd : ∀ i j, d i*d j=if i=j then d i else 0)
    (hc : ∑ i, d i=1)
    (ht : ∀ l, (a l).trace=2 ∧ (d l).trace=2)
    (hn : Fintype.card L=4) :
    Module.finrank K (LinearMap.range (coefficient a d).mulVecLin)=16 := by
  let f := (coefficient a d).mulVecLin
  have hp : LinearMap.IsProj (LinearMap.range f) f :=
    (LinearMap.isProj_range_iff_isIdempotentElem f).mpr
      (projection_idempotent a d ha hd hc)
  have h := hp.trace
  change LinearMap.trace K (V (I:=I) → K) (coefficient a d).toLin' =
    (Module.finrank K (LinearMap.range f) : K) at h
  rw [Matrix.trace_toLin'_eq,trace_coefficient] at h
  have hh : (∑ l : L, (d l).trace*(a l).trace)=(16 : K) := by
    simp_rw [(fun l => (ht l).1),(fun l => (ht l).2)]
    norm_num [hn]
  rw [hh] at h
  exact_mod_cast h.symm

/-- A member of the projected range satisfies all four exact
intertwining equations. -/
theorem range_intertwines (a d : L → M (K:=K) (I:=I))
    (ha : ∀ i j, a i*a j=if i=j then a i else 0)
    (hd : ∀ i j, d i*d j=if i=j then d i else 0)
    (x : LinearMap.range (coefficient a d).mulVecLin) (j : L) :
    d j*unflatten x.1=unflatten x.1*a j := by
  obtain ⟨y,hy⟩ := x.2
  change (coefficient a d).mulVec y=x.1 at hy
  rw [← flatten_unflatten y,coefficient_action] at hy
  have hx := congrArg unflatten hy
  rw [unflatten_flatten] at hx
  rw [← hx]
  exact intertwiner_relation a d ha hd _ j

/-- Choosing a basis of the actual range gives sixteen coordinates,
rather than assuming a numerical tangent dimension. -/
noncomputable def coordinateBasis (a d : L → M (K:=K) (I:=I))
    (h : Module.finrank K (LinearMap.range (coefficient a d).mulVecLin)=16) :
    Module.Basis (Fin 16) K (LinearMap.range (coefficient a d).mulVecLin) :=
  (Module.finBasis K _).reindex (finCongr h)

end Brent.Paper2.Spectral.IntertwinerDimension
