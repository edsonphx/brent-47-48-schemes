import Brent.Paper2.Nonlinear.SmallDet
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

private theorem sum_row_major (f : Fin 4 → Fin 4 → R) :
    (∑ k : Fin 16,f (Fin.ofNat 4 (k.val/4)) (Fin.ofNat 4 k.val))=
      ∑ p : Fin 4,∑ q : Fin 4,f p q := by
  simp [Fin.sum_univ_succ,Fin.ofNat,add_assoc]

/-- The row-major flattening convention matches the archived Kronecker
operator, with transpose on the right multiplication factor. -/
theorem kron_action (a b x : M R 4) :
    (kron a b.transpose).mulVec (vec x)=vec (a*x*b) := by
  funext i
  change (∑ k : Fin 16,
      (a (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 (k.val/4))*
        b (Fin.ofNat 4 k.val) (Fin.ofNat 4 i.val))*
        x (Fin.ofNat 4 (k.val/4)) (Fin.ofNat 4 k.val))=
    (a*x*b) (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 i.val)
  rw [sum_row_major (fun p q =>
    a (Fin.ofNat 4 (i.val/4)) p*b q (Fin.ofNat 4 i.val)*x p q)]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  ring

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

/-- The original finite projector acts by the quartic divided difference
after the right reference block has been applied. -/
theorem projector_action (h j : M R 8) (g : Fin 2) (e : M R 4) :
    (projector h j g).mulVec (vec e)=
      vec (dd (block (h*j) g) (block (h*j) (other g)) (e*block j (other g))) := by
  let a := block (h*j) g
  let b := block (h*j) (other g)
  unfold projector
  rw [← Matrix.mulVec_mulVec,right_action]
  change (((∑ i : Fin 4,(kron a 1)^i.val*(kron 1 b.transpose)^(3-i.val))+
    ∑ k : Fin 3,SmallDet.coeff a (k.val+1) •
      (∑ i : Fin 3,if i.val≤k.val then
        (kron a 1)^i.val*(kron 1 b.transpose)^(k.val-i.val) else 0))).mulVec
      (vec (e*block j (other g)))=
    vec (dd a b (e*block j (other g)))
  simp [dd,Fin.sum_univ_succ,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.zero_mulVec]
  simp only [← Matrix.mulVec_mulVec,left_pow_action,right_pow_action,
    left_action,right_action,mul_assoc]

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
  rw [projector_action,he,dd_annihilates _ _ x hc,vec_zero]


/-- Block extraction over the coordinate ring itself, where inverses
and field-only block lemmas cannot be used. -/
def blockAt8 (a : M R 8) (g h : Fin 2) : M R 4 :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

def Even8 (a : M R 8) : Prop :=
  ∀ i j : Fin 8, i.val/4≠j.val/4 → a i j=0

def offBlock (a : M R 8) (g : Fin 2) : M R 4 := blockAt8 a g (other g)

private theorem sum_block_indices (f : Fin 8 → R) :
    (∑ k : Fin 8,f k)=
      ∑ g : Fin 2,∑ i : Fin 4,f (Fin.ofNat 8 (4*g.val+i.val)) := by
  simp [Fin.sum_univ_succ,Fin.ofNat,add_assoc]

private theorem block_index_div (g : Fin 2) (i : Fin 4) :
    (Fin.ofNat 8 (4*g.val+i.val)).val/4=g.val := by
  fin_cases g <;> fin_cases i <;> decide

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
  apply Matrix.ext
  intro i j
  change (∑ k : Fin 8,a (Fin.ofNat 8 (4*g.val+i.val)) k*
      b k (Fin.ofNat 8 (4*h.val+j.val)))=
    ∑ k : Fin 4,a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+k.val))*
      b (Fin.ofNat 8 (4*g.val+k.val)) (Fin.ofNat 8 (4*h.val+j.val))
  rw [sum_block_indices]
  apply Fintype.sum_eq_single g
  intro t htg
  apply Finset.sum_eq_zero
  intro k _
  rw [ha _ _ (by
    rw [block_index_div,block_index_div]
    exact fun he => htg (Fin.ext he.symm)),zero_mul]

theorem blockAt8_right (a b : M R 8) (hb : Even8 b) (g h : Fin 2) :
    blockAt8 (a*b) g h=blockAt8 a g h*block b h := by
  apply Matrix.ext
  intro i j
  change (∑ k : Fin 8,a (Fin.ofNat 8 (4*g.val+i.val)) k*
      b k (Fin.ofNat 8 (4*h.val+j.val)))=
    ∑ k : Fin 4,a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+k.val))*
      b (Fin.ofNat 8 (4*h.val+k.val)) (Fin.ofNat 8 (4*h.val+j.val))
  rw [sum_block_indices]
  apply Fintype.sum_eq_single h
  intro t hth
  apply Finset.sum_eq_zero
  intro k _
  rw [hb _ _ (by
    rw [block_index_div,block_index_div]
    exact fun he => hth (Fin.ext he)),mul_zero]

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
    Matrix.mul_one,Matrix.neg_mul,smul_smul,neg_smul,mul_comm r q] using h

/-- The divided-difference projector annihilates the actual
full-matrix cross numerator. The only spectral premise is common
even characteristic polynomial, as in C191. -/
theorem projector_cross (h j n : M R 8) (g : Fin 2)
    (hh : Even8 h) (hj : Even8 j)
    (hc : (block (h*j) g).charpoly=(block (h*j) (other g)).charpoly) :
    (projector h j g).mulVec
      (vec (offBlock (CommutatorIdentities.cross h j n) g))=0 := by
  apply projector_annihilates h j g _ (offBlock (n*j) g) hc
  have he : blockAt8 (CommutatorIdentities.cross h j n*j) g (other g)=
      blockAt8 (h*j*(n*j)-n*j*(h*j)) g (other g) :=
    congrArg (fun M : M R 8 => offBlock M g)
    (CommutatorIdentities.cross_normalized h j n)
  rw [blockAt8_right _ _ hj,blockAt8_sub,
    blockAt8_left _ _ (even8_mul hh hj),
    blockAt8_right _ _ (even8_mul hh hj)] at he
  exact he

end Brent.Paper2.Nonlinear.CrossProjectorBinding
