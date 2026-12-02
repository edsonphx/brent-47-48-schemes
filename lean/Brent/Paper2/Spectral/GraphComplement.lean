import Brent.Paper2.Spectral.ProjectorTransport

/-! Equivariant complement to the marked invariant graph. No
choice of a simultaneous eigenbasis is necessary for this step.
In graph coordinates the joint projectors are upper triangular.
Averaging the standard projection over their four summands splits
the extension, by an explicit unipotent change of frame. -/
namespace Brent.Paper2.Spectral.GraphComplement
open scoped BigOperators
open GraphTransport

variable {A L : Type*} [Ring A] [Fintype L] [DecidableEq L]

def shear (t : A) : B (A:=A) := block 1 0 t 1
def unshear (t : A) : B (A:=A) := shear (-t)

theorem unshear_shear (t : A) : unshear t * shear t = 1 := by
  simp [unshear,shear,block_mul,block_one]

theorem shear_unshear (t : A) : shear t * unshear t = 1 := by
  simp [unshear,shear,block_mul,block_one]

theorem shear_triangular (P : B (A:=A)) (t : A)
    (h : invariant P t) :
    unshear t * P * shear t =
      block (top P t) (P 0 1) 0 (P 1 1-t*P 0 1) := by
  rw [← block_eta P]
  simp [unshear,shear,block_mul,top,bottom,block] at h ⊢
  constructor
  · calc
      _ = (P 1 0+P 1 1*t)-t*(P 0 0+P 0 1*t) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr h
  · noncomm_ring

def averaging (p : L → B (A:=A)) : B (A:=A) :=
  ∑ l, p l * diag 1 0 * p l

theorem averaging_commutes (p : L → B (A:=A))
    (hp : ∀ i j, p i*p j=if i=j then p i else 0) (l : L) :
    Commute (p l) (averaging p) := by
  classical
  show p l * averaging p = averaging p * p l
  have hl : p l * averaging p = p l * diag 1 0 * p l := by
    rw [averaging,Finset.mul_sum]
    calc
      _ = ∑ i : L, if l=i then p i*diag 1 0*p i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← mul_assoc,← mul_assoc,hp l i]
        split
        · rename_i h
          subst i
          rfl
        · simp
      _ = _ := by simp [eq_comm]
  have hr : averaging p * p l = p l * diag 1 0 * p l := by
    rw [averaging,Finset.sum_mul]
    calc
      _ = ∑ i : L, if i=l then p i*diag 1 0*p i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_assoc,hp i l]
        split <;> simp
      _ = _ := by simp
  exact hl.trans hr.symm

def offset (a b : L → A) : A := ∑ l, a l*b l

theorem averaging_shape (a b d : L → A)
    (ha : ∀ l, a l*a l=a l) (hs : ∑ l, a l=1) :
    averaging (fun l => block (a l) (b l) 0 (d l)) =
      block 1 (offset a b) 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [averaging,diag,block_mul,block,Matrix.sum_apply,ha,hs,offset]

def splitFrame (c : A) : B (A:=A) := block 1 (-c) 0 1
def splitInverse (c : A) : B (A:=A) := block 1 c 0 1

theorem split_left (c : A) : splitInverse c*splitFrame c=1 := by
  simp [splitInverse,splitFrame,block_mul,block_one]

theorem split_right (c : A) : splitFrame c*splitInverse c=1 := by
  simp [splitInverse,splitFrame,block_mul,block_one]

/-- The same complement diagonalizes every joint projector. -/
theorem split_projector (a b d : L → A)
    (hp : ∀ i j,
      block (a i) (b i) 0 (d i)*block (a j) (b j) 0 (d j)=
        if i=j then block (a i) (b i) 0 (d i) else 0)
    (ha : ∀ l, a l*a l=a l) (hs : ∑ l, a l=1) (l : L) :
    block (a l) (b l) 0 (d l)*splitFrame (offset a b)=
      splitFrame (offset a b)*diag (a l) (d l) := by
  let c := offset a b
  have h := (averaging_commutes
    (fun l => block (a l) (b l) 0 (d l)) hp l).eq
  rw [averaging_shape a b d ha hs] at h
  have h₁ := congrArg (fun M : B (A:=A) => M 0 1) h
  simp [block_mul,block] at h₁
  change a l*c=b l+c*d l at h₁
  simp only [splitFrame,diag,block_mul,one_mul,mul_one,mul_zero,
    zero_mul,zero_add,add_zero,mul_neg,neg_mul,neg_zero]
  congr 1
  change -(a l*c)+b l= -(c*d l)
  rw [h₁]
  abel

/-- Maps from the upper marked summand to its invariant complement
are projected onto the intertwiners. This projection is a retraction,
so no independent-coordinate recovery is lost. -/
def intertwiner (a d : L → A) (x : A) : A := ∑ i, d i*x*a i

theorem intertwiner_relation (a d : L → A)
    (ha : ∀ i j, a i*a j=if i=j then a i else 0)
    (hd : ∀ i j, d i*d j=if i=j then d i else 0)
    (x : A) (j : L) :
    d j*intertwiner a d x=intertwiner a d x*a j := by
  classical
  have hl : d j*intertwiner a d x=d j*x*a j := by
    rw [intertwiner,Finset.mul_sum]
    calc
      _ = ∑ i : L, if j=i then d j*x*a i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← mul_assoc,← mul_assoc,hd j i]
        split <;> simp
      _ = _ := by simp [eq_comm]
  have hr : intertwiner a d x*a j=d j*x*a j := by
    rw [intertwiner,Finset.sum_mul]
    calc
      _ = ∑ i : L, if i=j then d i*x*a i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_assoc,ha i j]
        split <;> simp
      _ = _ := by simp
  exact hl.trans hr.symm

theorem intertwiner_retract (a d : L → A)
    (hd : ∀ i, d i*d i=d i) (hs : ∑ i, d i=1)
    (x : A) (hx : ∀ i, d i*x=x*a i) :
    intertwiner a d x=x := by
  unfold intertwiner
  calc
    _ = ∑ i, d i*x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_assoc,← hx i,← mul_assoc,hd i]
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem invariant_intertwiner (a d : L → A)
    (ha : ∀ i j, a i*a j=if i=j then a i else 0)
    (hd : ∀ i j, d i*d j=if i=j then d i else 0)
    (x : A) (j : L) :
    invariant (diag (a j) (d j)) (intertwiner a d x) := by
  simpa [invariant,top,bottom,diag,block] using intertwiner_relation a d ha hd x j

end Brent.Paper2.Spectral.GraphComplement
