import Brent.Paper2.Nonlinear.CrossPolynomialOperator

/-! Matrix-to-coefficient binding for the 48 interior cross rows.
The projector is a divided difference, not a numerical eigenvector
calculation. The proof works over an arbitrary commutative ring, hence
also over the coordinate ring of the receiving cubic. -/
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
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Matrix.mulVec_mulVec,left_action,ih]
    simp only [pow_succ,mul_assoc]

theorem right_pow_action (b x : M R 4) (n : Nat) :
    ((kron (1 : M R 4) b.transpose)^n).mulVec (vec x)=vec (x*b^n) := by
  induction n with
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

end Brent.Paper2.Nonlinear.CrossProjectorBinding
