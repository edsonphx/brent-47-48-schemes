import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.GraphAxisBoundary

/-! Exact ratio-free graph remainder for the physical pure cubic odd
numerator. The eta correction and the Mobius ratio are removed before
the matrix products are formed. The two remainder matrices below are
fixed-source expressions, independent of either chosen graph root.

This module establishes the reduction, not the vanishing of the two
remainder matrices. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddCubicGraph
open PhysicalSource ActualNumerators ActualDonorCancellation
open ActualDonorDivision ActualOddRulingDegree CubicBalance
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def oddA (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  Ea b • R b.physical (oddIndex h) + Ba b h

def oddB (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  Ec b • R b.physical (oddIndex h) + Bc b h

def oddU (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  (-cg b.physical) • oddA b h - oddB b h

def oddV (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  -oddA b h

def constantOdd (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  Lrow b 0 * oddU b h + b.A • (Lrow b 1 * oddV b h)

def linearOdd (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  Lrow b 0 * oddV b h + Lrow b 1 * oddU b h -
    cg b.physical • (Lrow b 1 * oddV b h)

def Zadj (b : GraphBase K) : M8 (K:=K) :=
  padj (PhysicalReference.weightedZ b)

def raw00 (b : GraphBase K) : M8 (K:=K) :=
  constantOdd b 0 * Zadj b * constantOdd b 1 -
    constantOdd b 1 * Zadj b * constantOdd b 0

def raw01 (b : GraphBase K) : M8 (K:=K) :=
  constantOdd b 0 * Zadj b * linearOdd b 1 +
    linearOdd b 0 * Zadj b * constantOdd b 1 -
    constantOdd b 1 * Zadj b * linearOdd b 0 -
    linearOdd b 1 * Zadj b * constantOdd b 0

def raw11 (b : GraphBase K) : M8 (K:=K) :=
  linearOdd b 0 * Zadj b * linearOdd b 1 -
    linearOdd b 1 * Zadj b * linearOdd b 0

def remainder0 (b : GraphBase K) : M8 (K:=K) :=
  raw00 b + b.A • raw11 b

def remainder1 (b : GraphBase K) : M8 (K:=K) :=
  raw01 b - cg b.physical • raw11 b

/-- This calculation uses the actual boundary mixing, not an
independently fitted odd numerator. The entire eta row drops out. -/
theorem boundaryNumerator_at_root (b : GraphBase K) (x y : K)
    (hs : x+y = -cg b.physical) (h : Fin 2) :
    GraphAxis.boundaryNumerator b y h =
      oddU b h + x • oddV b h := by
  have hy : y = -cg b.physical-x := by linear_combination hs
  rw [hy]
  simp only [GraphAxis.boundaryNumerator,oddU,oddV,oddA,oddB,
    smul_add,smul_neg,smul_smul,sub_smul,add_smul]
  module

/-- Multiplying the boundary odd numerator by the actual alternating
reference and reducing modulo the graph equation requires only the
two fixed matrices constantOdd and linearOdd. -/
theorem frozen_numerator_at_root (b : GraphBase K) (x y : K)
    (hs : x+y = -cg b.physical) (hp : x*y = -b.A)
    (h : Fin 2) :
    (Lrow b 0+x • Lrow b 1)*GraphAxis.boundaryNumerator b y h =
      constantOdd b h+x • linearOdd b h := by
  have hxx : x*x = b.A-cg b.physical*x := by
    linear_combination x*hs-hp
  rw [boundaryNumerator_at_root b x y hs h]
  calc
    _ = Lrow b 0*oddU b h+
        x • (Lrow b 0*oddV b h+Lrow b 1*oddU b h)+
        (x*x) • (Lrow b 1*oddV b h) := by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
        Matrix.smul_mul,smul_add,smul_smul]
      module
    _ = _ := by
      rw [hxx]
      simp only [constantOdd,linearOdd,smul_add,smul_sub,
        sub_smul,smul_smul]
      module

/-- At a graph root the actual pole-cleared affine donor numerator
is just the frozen graph numerator multiplied by rulingD.
No reference inverse or eta division is needed here. -/
theorem rulingF_at_graph (b : GraphBase K) (p x y : K)
    (hs : x+y = -cg b.physical) (hp : x*y = -b.A)
    (hr : Ea b+p*Ec b=0) (h : Fin 2) :
    rulingF b p x h =
      rulingD p x • ((Lrow b 0+x • Lrow b 1)*
        GraphAxis.boundaryNumerator b y h) := by
  have hN : rulingN b p x = rulingD p x*y := by
    unfold rulingN rulingD
    linear_combination -hs-p*hp
  have hB : rulingN b p x+cg b.physical*rulingD p x =
      -(x*rulingD p x) := by
    rw [hN]
    linear_combination rulingD p x*hs
  have hA : b.A*rulingD p x = -(x*rulingD p x*y) := by
    linear_combination rulingD p x*hp
  have hscale :
      (p*cg b.physical+b.A*p^2-1)*Ec b =
        rulingD p x*(y*Ea b-Ec b) := by
    have hea : Ea b = -p*Ec b := by linear_combination hr
    rw [hea]
    symm
    calc
      _ = -(rulingD p x*y)*p*Ec b-rulingD p x*Ec b := by ring
      _ = _ := by rw [← hN]; unfold rulingN rulingD; ring
  rw [rulingF,hscale,hB,hN,hA]
  simp only [GraphAxis.boundaryNumerator,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_add,smul_sub,smul_smul]
  module

theorem rulingF_reduced (b : GraphBase K) (p x y : K)
    (hs : x+y = -cg b.physical) (hp : x*y = -b.A)
    (hr : Ea b+p*Ec b=0) (h : Fin 2) :
    rulingF b p x h =
      rulingD p x • (constantOdd b h+x • linearOdd b h) := by
  rw [rulingF_at_graph b p x y hs hp hr h,
    frozen_numerator_at_root b x y hs hp h]

/-- Exact graph remainder of the actual K3. Both coefficient
matrices are independent of p, of the ordered roots, and of eta.
In particular a certificate for these two matrices proves both
graph-root zeros simultaneously. -/
theorem K3_graph_remainder (b : GraphBase K) (p x y : K)
    (hs : x+y = -cg b.physical) (hp : x*y = -b.A)
    (hr : Ea b+p*Ec b=0) :
    K3 b p x =
      (rulingD p x)^2 • (remainder0 b+x • remainder1 b) := by
  have hxx : x*x = b.A-cg b.physical*x := by
    linear_combination x*hs-hp
  unfold K3
  rw [rulingF_reduced b p x y hs hp hr 0,
    rulingF_reduced b p x y hs hp hr 1]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two]
  change (rulingD p x)^2 •
    ((constantOdd b 0+x • linearOdd b 0)*Zadj b*
        (constantOdd b 1+x • linearOdd b 1))-
    (rulingD p x)^2 •
    ((constantOdd b 1+x • linearOdd b 1)*Zadj b*
        (constantOdd b 0+x • linearOdd b 0))=_
  rw [← smul_sub]
  congr 1
  calc
    _ = raw00 b+x • raw01 b+(x*x) • raw11 b := by
      simp only [raw00,raw01,raw11,Matrix.mul_add,Matrix.add_mul,
        Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,smul_smul]
      module
    _ = _ := by
      rw [hxx]
      simp only [remainder0,remainder1,smul_sub,sub_smul,smul_smul]
      module


/-! The two fixed graph remainder matrices are block diagonal by
physical parity. This proof works before division by any scalar
and does not appeal to rank or sampled vanishing. -/
private def oddSupport (A : M8 (K:=K)) : Prop :=
  ∀ i j : Fin 8, i.val/4=j.val/4 → A i j=0

private theorem odd_add {A B : M8 (K:=K)}
    (ha : oddSupport A) (hb : oddSupport B) : oddSupport (A+B) := by
  intro i j h
  simp [Matrix.add_apply,ha i j h,hb i j h]

private theorem odd_sub {A B : M8 (K:=K)}
    (ha : oddSupport A) (hb : oddSupport B) : oddSupport (A-B) := by
  intro i j h
  simp [Matrix.sub_apply,ha i j h,hb i j h]

private theorem odd_neg {A : M8 (K:=K)} (ha : oddSupport A) : oddSupport (-A) := by
  intro i j h
  simp [Matrix.neg_apply,ha i j h]

private theorem odd_smul (c : K) {A : M8 (K:=K)}
    (ha : oddSupport A) : oddSupport (c • A) := by
  intro i j h
  simp [Matrix.smul_apply,ha i j h]

private theorem even_odd {A B : M8 (K:=K)}
    (ha : even A) (hb : oddSupport B) : oddSupport (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i.val/4=k.val/4
  · rw [hb k j (hk.symm.trans hij),mul_zero]
  · rw [ha i k hk,zero_mul]

private theorem odd_even {A B : M8 (K:=K)}
    (ha : oddSupport A) (hb : even B) : oddSupport (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val/4=j.val/4
  · rw [ha i k (hij.trans hk.symm),zero_mul]
  · rw [hb k j hk,mul_zero]

private theorem odd_odd {A B : M8 (K:=K)}
    (ha : oddSupport A) (hb : oddSupport B) : even (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i.val/4=k.val/4
  · rw [ha i k hk,zero_mul]
  · have hi := i.isLt
    have hj := j.isLt
    have hkl := k.isLt
    have hkj : k.val/4=j.val/4 := by omega
    rw [hb k j hkj,mul_zero]

private theorem donor_odd (b : Base K) (h : Fin 4) (hh : 2≤h.val) :
    oddSupport (D b h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hh' := h.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [D,graded,hp]

private theorem receiver_odd (b : Base K) (h : Fin 4) (hh : 2≤h.val) :
    oddSupport (R b h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hh' := h.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [R,graded,hp]

private theorem mix_odd (b : GraphBase K) (M : M2 (K:=K)) (h : Fin 2) :
    oddSupport (fullMix b M h) := by
  unfold fullMix
  exact odd_add (odd_smul _ (donor_odd _ 2 (by decide)))
    (odd_smul _ (donor_odd _ 3 (by decide)))

private theorem slice_odd (b : GraphBase K) (h : Fin 2) :
    oddSupport (R b.physical (oddIndex h)) := by
  apply receiver_odd
  fin_cases h <;> decide

private theorem oddA_support (b : GraphBase K) (h : Fin 2) :
    oddSupport (oddA b h) :=
  odd_add (odd_smul _ (slice_odd b h)) (mix_odd _ _ _)

private theorem oddB_support (b : GraphBase K) (h : Fin 2) :
    oddSupport (oddB b h) :=
  odd_add (odd_smul _ (slice_odd b h)) (mix_odd _ _ _)

private theorem oddU_support (b : GraphBase K) (h : Fin 2) :
    oddSupport (oddU b h) :=
  odd_sub (odd_smul _ (oddA_support b h)) (oddB_support b h)

private theorem oddV_support (b : GraphBase K) (h : Fin 2) :
    oddSupport (oddV b h) := odd_neg (oddA_support b h)

private theorem constant_support (b : GraphBase K) (h : Fin 2) :
    oddSupport (constantOdd b h) :=
  odd_add (even_odd (Lrow_even b 0 (by decide)) (oddU_support b h))
    (odd_smul _ (even_odd (Lrow_even b 1 (by decide)) (oddV_support b h)))

private theorem linear_support (b : GraphBase K) (h : Fin 2) :
    oddSupport (linearOdd b h) :=
  odd_sub (odd_add (even_odd (Lrow_even b 0 (by decide)) (oddV_support b h))
    (even_odd (Lrow_even b 1 (by decide)) (oddU_support b h)))
    (odd_smul _ (even_odd (Lrow_even b 1 (by decide)) (oddV_support b h)))

private theorem even_word (b : GraphBase K) {A B : M8 (K:=K)}
    (ha : oddSupport A) (hb : oddSupport B) : even (A*Zadj b*B) :=
  odd_odd (odd_even ha (padj_even _)) hb

theorem raw00_even (b : GraphBase K) : even (raw00 b) :=
  even_sub (even_word b (constant_support b 0) (constant_support b 1))
    (even_word b (constant_support b 1) (constant_support b 0))

theorem raw01_even (b : GraphBase K) : even (raw01 b) :=
  even_sub (even_sub (even_add
    (even_word b (constant_support b 0) (linear_support b 1))
    (even_word b (linear_support b 0) (constant_support b 1)))
    (even_word b (constant_support b 1) (linear_support b 0)))
    (even_word b (linear_support b 1) (constant_support b 0))

theorem raw11_even (b : GraphBase K) : even (raw11 b) :=
  even_sub (even_word b (linear_support b 0) (linear_support b 1))
    (even_word b (linear_support b 1) (linear_support b 0))

theorem remainder0_even (b : GraphBase K) : even (remainder0 b) :=
  even_add (raw00_even b) (even_smul _ (raw11_even b))

theorem remainder1_even (b : GraphBase K) : even (remainder1 b) :=
  even_sub (raw01_even b) (even_smul _ (raw11_even b))

end
end Brent.Paper2.Nonlinear.Receiving.OddCubicGraph
