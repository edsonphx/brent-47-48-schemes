import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.Agent57GraphAxisBoundary

/-! Exact ratio-free graph remainder for the physical pure cubic odd
numerator. The eta correction and the Mobius ratio are removed before
the matrix products are formed. The two remainder matrices below are
fixed-source expressions, independent of either chosen graph root.

This module establishes the reduction, not the vanishing of the two
remainder matrices. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent82OddCubicGraph
open PhysicalSource ActualNumerators ActualDonorCancellation
open ActualDonorDivision ActualOddRulingDegree
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def oddA (b : GraphBase K) (h : Fin 2) : M8 :=
  Ea b • R b.physical (oddIndex h) + Ba b h

def oddB (b : GraphBase K) (h : Fin 2) : M8 :=
  Ec b • R b.physical (oddIndex h) + Bc b h

def oddU (b : GraphBase K) (h : Fin 2) : M8 :=
  (-cg b.physical) • oddA b h - oddB b h

def oddV (b : GraphBase K) (h : Fin 2) : M8 :=
  -oddA b h

def constantOdd (b : GraphBase K) (h : Fin 2) : M8 :=
  Lrow b 0 * oddU b h + b.A • (Lrow b 1 * oddV b h)

def linearOdd (b : GraphBase K) (h : Fin 2) : M8 :=
  Lrow b 0 * oddV b h + Lrow b 1 * oddU b h -
    cg b.physical • (Lrow b 1 * oddV b h)

def Zadj (b : GraphBase K) : M8 :=
  padj (PhysicalReference.weightedZ b)

def raw00 (b : GraphBase K) : M8 :=
  constantOdd b 0 * Zadj b * constantOdd b 1 -
    constantOdd b 1 * Zadj b * constantOdd b 0

def raw01 (b : GraphBase K) : M8 :=
  constantOdd b 0 * Zadj b * linearOdd b 1 +
    linearOdd b 0 * Zadj b * constantOdd b 1 -
    constantOdd b 1 * Zadj b * linearOdd b 0 -
    linearOdd b 1 * Zadj b * constantOdd b 0

def raw11 (b : GraphBase K) : M8 :=
  linearOdd b 0 * Zadj b * linearOdd b 1 -
    linearOdd b 1 * Zadj b * linearOdd b 0

def remainder0 (b : GraphBase K) : M8 :=
  raw00 b + b.A • raw11 b

def remainder1 (b : GraphBase K) : M8 :=
  raw01 b - cg b.physical • raw11 b

/-- This calculation uses the actual boundary mixing, not an
independently fitted odd numerator. The entire eta row drops out. -/
theorem boundaryNumerator_at_root (b : GraphBase K) (x y : K)
    (hs : x+y = -cg b.physical) (h : Fin 2) :
    Agent57GraphAxis.boundaryNumerator b y h =
      oddU b h + x • oddV b h := by
  have hy : y = -cg b.physical-x := by linear_combination hs
  rw [hy]
  simp only [Agent57GraphAxis.boundaryNumerator,oddU,oddV,oddA,oddB,
    smul_add,smul_neg,smul_smul,sub_smul,add_smul]
  module

/-- Multiplying the boundary odd numerator by the actual alternating
reference and reducing modulo the graph equation requires only the
two fixed matrices constantOdd and linearOdd. -/
theorem frozen_numerator_at_root (b : GraphBase K) (x y : K)
    (hs : x+y = -cg b.physical) (hp : x*y = -b.A)
    (h : Fin 2) :
    (Lrow b 0+x • Lrow b 1)*Agent57GraphAxis.boundaryNumerator b y h =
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
        Agent57GraphAxis.boundaryNumerator b y h) := by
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
  simp only [Agent57GraphAxis.boundaryNumerator,Matrix.mul_add,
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

end
end Brent.Paper2.Nonlinear.Receiving.Agent82OddCubicGraph
