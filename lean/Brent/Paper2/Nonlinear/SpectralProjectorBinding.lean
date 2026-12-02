import Brent.Paper2.Nonlinear.CrossSpectralOperator
import Brent.Paper2.Nonlinear.CommutatorAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Exact matrix-to-Kronecker binding for the quartic divided-difference
projector. These commutative-ring identities depend only on the original
operator definitions and full-matrix commutator algebra. -/
namespace Brent.Paper2.Nonlinear.CrossProjectorBinding
open scoped BigOperators
open CrossPolynomialOperator

variable {R : Type*} [CommRing R]

def vec (a : M R 4) : Fin 16 → R :=
  fun i => a (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 i.val)

theorem vec_injective : Function.Injective (vec (R:=R)) := by
  intro a b h
  ext i j
  have he := congrFun h (Fin.ofNat 16 (4*i.val+j.val))
  fin_cases i <;> fin_cases j <;> exact he

@[simp] theorem vec_add (a b : M R 4) : vec (a+b)=vec a+vec b := rfl
@[simp] theorem vec_sub (a b : M R 4) : vec (a-b)=vec a-vec b := rfl
@[simp] theorem vec_smul (c : R) (a : M R 4) : vec (c • a)=c • vec a := rfl
@[simp] theorem vec_zero : vec (0 : M R 4)=0 := rfl

/-- The row-major flattening convention matches the archived Kronecker
operator, with transpose on the right multiplication factor. -/
theorem kron_action (a b x : M R 4) :
    (kron a b.transpose).mulVec (vec x)=vec (a*x*b) := by
  funext i
  fin_cases i <;>
    simp [kron,vec,Matrix.mulVec,dotProduct,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_succ] <;> ring

theorem left_action (a x : M R 4) :
    (kron a (1 : M R 4)).mulVec (vec x)=vec (a*x) := by
  simpa using kron_action a (1 : M R 4) x

theorem right_action (b x : M R 4) :
    (kron (1 : M R 4) b.transpose).mulVec (vec x)=vec (x*b) := by
  simpa using kron_action (1 : M R 4) b x

theorem left_pow_action (a x : M R 4) (n : Nat) :
    ((kron a (1 : M R 4))^n).mulVec (vec x)=vec (a^n*x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec,left_action,ih]
    simp only [pow_succ,mul_assoc]

theorem right_pow_action (b x : M R 4) (n : Nat) :
    ((kron (1 : M R 4) b.transpose)^n).mulVec (vec x)=vec (x*b^n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec,right_action,ih]
    simp only [pow_succ',mul_assoc]

/-- Telescoping divided differences for a quartic, in the same order
as the executable cross projector. -/
def dd (a b x : M R 4) : M R 4 :=
  (∑ i : Fin 4,a^i.val*x*b^(3-i.val))+
    ∑ k : Fin 3,(SmallDet.coeff a (k.val+1)) •
      (∑ i : Fin 3,if i.val≤k.val then
        a^i.val*x*b^(k.val-i.val) else 0)

def quartic (a b : M R 4) : M R 4 :=
  b^4+SmallDet.c3 a • b^3+SmallDet.c2 a • b^2+
    SmallDet.c1 a • b+SmallDet.det4 a • (1 : M R 4)

theorem quartic_self (a : M R 4) : quartic a a=0 := by
  have h := Matrix.aeval_self_charpoly a
  rw [SmallDet.charpoly_formula] at h
  simpa [quartic,Algebra.smul_def] using h

theorem quartic_common (a b : M R 4) (h : a.charpoly=b.charpoly) :
    quartic a b=0 := by
  have he := Matrix.aeval_self_charpoly b
  rw [← h,SmallDet.charpoly_formula] at he
  simpa [quartic,Algebra.smul_def] using he

/-- Each monomial divided difference telescopes. Here the degrees are
at most four, so a fixed expansion gives the full ring identity. -/
theorem dd_bracket (a b x : M R 4) :
    dd a b (a*x-x*b)=quartic a a*x-x*quartic a b := by
  simp [dd,quartic,SmallDet.coeff,Fin.sum_univ_succ,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add,
    pow_succ,sub_eq_add_neg,mul_assoc]
  module

theorem dd_annihilates (a b x : M R 4) (h : a.charpoly=b.charpoly) :
    dd a b (a*x-x*b)=0 := by
  rw [dd_bracket,quartic_self,quartic_common a b h,zero_mul,mul_zero,sub_self]

/-- The evaluated projector annihilates a cross numerator whenever
its normalized block is the bracket of the two even blocks.
The common characteristic polynomial condition is exactly the
receiving cubic relation; it is not inferred from modular samples. -/
theorem projector_annihilates (h j : M R 8) (g : Fin 2)
    (e x : M R 4)
    (hc : (block (h*j) g).charpoly=(block (h*j) (other g)).charpoly)
    (he : e*block j (other g)=
      block (h*j) g*x-x*block (h*j) (other g)) :
    (projector h j g).mulVec (vec e)=0 := by
  let a := block (h*j) g
  let b := block (h*j) (other g)
  have hstep (m n : Nat) (z : M R 4) :
      ((kron a 1)^m*(kron 1 b.transpose)^n).mulVec (vec z)=
        vec (a^m*z*b^n) := by
    rw [← Matrix.mulVec_mulVec,right_pow_action,left_pow_action,mul_assoc]
  have hsum {ι : Type*} [Fintype ι] (f : ι → M R 16)
      (z : Fin 16 → R) :
      (∑ i,f i).mulVec z=∑ i,(f i).mulVec z := by
    classical
    exact Matrix.sum_mulVec Finset.univ f z
  unfold projector
  rw [← Matrix.mulVec_mulVec,right_action,he]
  change (((∑ i : Fin 4,(kron a 1)^i.val*(kron 1 b.transpose)^(3-i.val))+
    ∑ k : Fin 3,SmallDet.coeff a (k.val+1) •
      (∑ i : Fin 3,if i.val≤k.val then
        (kron a 1)^i.val*(kron 1 b.transpose)^(k.val-i.val) else 0))).mulVec
      (vec (a*x-x*b))=0
  rw [Matrix.add_mulVec,hsum,hsum]
  simp only [Matrix.smul_mulVec,hsum]
  simp_rw [hstep]
  -- Finite sums of the flattened matrices coincide with flattening
  -- their sum; the bound 3 is part of the archived projector.
  have hz := dd_annihilates a b x hc
  have hv := congrArg vec hz
  simpa [dd,Fin.sum_univ_succ,Matrix.zero_mulVec,hstep] using hv


/-- Block extraction over the coordinate ring itself, where inverses
and field-only block lemmas cannot be used. -/
def blockAt8 (a : M R 8) (g h : Fin 2) : M R 4 :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

def Even8 (a : M R 8) : Prop :=
  ∀ i j : Fin 8, i.val/4≠j.val/4 → a i j=0

def offBlock (a : M R 8) (g : Fin 2) : M R 4 := blockAt8 a g (other g)

theorem even8_mul {a b : M R 8} (ha : Even8 a) (hb : Even8 b) :
    Even8 (a*b) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i.val/4=k.val/4
  · have hkj : k.val/4≠j.val/4 := fun h => hij (hik.trans h)
    rw [hb k j hkj,mul_zero]
  · rw [ha i k hik,zero_mul]

theorem blockAt8_left (a b : M R 8) (ha : Even8 a) (g h : Fin 2) :
    blockAt8 (a*b) g h=block a g*blockAt8 b g h := by
  unfold Even8 at ha
  ext i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [blockAt8,block,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.ofNat,ha]

theorem blockAt8_right (a b : M R 8) (hb : Even8 b) (g h : Fin 2) :
    blockAt8 (a*b) g h=blockAt8 a g h*block b h := by
  unfold Even8 at hb
  ext i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [blockAt8,block,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.ofNat,hb]

@[simp] theorem blockAt8_add (a b : M R 8) (g h : Fin 2) :
    blockAt8 (a+b) g h=blockAt8 a g h+blockAt8 b g h := rfl
@[simp] theorem blockAt8_sub (a b : M R 8) (g h : Fin 2) :
    blockAt8 (a-b) g h=blockAt8 a g h-blockAt8 b g h := rfl
@[simp] theorem blockAt8_smul (c : R) (a : M R 8) (g h : Fin 2) :
    blockAt8 (c • a) g h=c • blockAt8 a g h := rfl

theorem scalar_central (c : R) (a : M R 8) :
    Commute (c • (1 : M R 8)) a := by
  show (c • (1 : M R 8))*a=a*(c • (1 : M R 8))
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

/-- C195-F root swap with the two scalar affine-inverse identities.
No cubic coefficient vanishing and no commutation of odd slices
is assumed. This is valid over the quotient coordinate ring. -/
theorem full_root_swap (hl hm jl jm n : M R 8) (q r : R)
    (h1 : jl*hl=q • (1 : M R 8)) (h2 : hl*jl=q • (1 : M R 8))
    (h3 : hm*jm=r • (1 : M R 8)) (h4 : jm*hm=r • (1 : M R 8)) :
    (hm*jl)*CommutatorIdentities.cross hl jm n*(jl*hm)=
      -(q*r) • CommutatorIdentities.cross hm jl n := by
  have h := CommutatorIdentities.root_swap hl hm jl jm n
    (q • (1 : M R 8)) (r • (1 : M R 8))
    (scalar_central q) (scalar_central r) h1 h2 h3 h4
  simpa only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,Matrix.neg_mul,smul_smul,neg_smul] using h

/-- The divided-difference projector annihilates the actual
full-matrix cross numerator. The only spectral premise is common
even characteristic polynomial, as in C191. -/
theorem projector_cross (h j n : M R 8) (g : Fin 2)
    (hh : Even8 h) (hj : Even8 j)
    (hc : (block (h*j) g).charpoly=(block (h*j) (other g)).charpoly) :
    (projector h j g).mulVec
      (vec (offBlock (CommutatorIdentities.cross h j n) g))=0 := by
  apply projector_annihilates h j g _ (offBlock (n*j) g) hc
  have he := congrArg (fun M : M R 8 => offBlock M g)
    (CommutatorIdentities.cross_normalized h j n)
  unfold offBlock CommutatorIdentities.bracket at he
  rw [blockAt8_right _ _ hj,blockAt8_sub,
    blockAt8_left _ _ (even8_mul hh hj),
    blockAt8_right _ _ (even8_mul hh hj)] at he
  exact he

end Brent.Paper2.Nonlinear.CrossProjectorBinding
