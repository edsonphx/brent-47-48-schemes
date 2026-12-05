import Brent.Paper2.Nonlinear.RankWitnessCubic
import Brent.Paper2.Nonlinear.RulingDegree

/-! The sample points must lift through the receiving cubic, not merely
be valid finite-field points. These are exact derivative nonvanishing
checks for the ordinary samples and for the two equations cutting out
the donor-only boundary. The determinant direction is the actual
coefficient of t in det(A+tB), via column multilinearity. -/
namespace Brent.Paper2.Nonlinear.SampleTransversality

open scoped BigOperators
open Polynomial
variable {R : Type*} [CommRing R]
abbrev M4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

def replaceColumn (a b : M4 R) (k : Fin 4) : M4 R :=
  fun i j => if j=k then b i j else a i j

def direction (a b : M4 R) : R :=
  ∑ k : Fin 4, SmallDet.det4 (replaceColumn a b k)

noncomputable def affine (a b : M4 R) : M4 R[X] :=
  fun i j => C (a i j)+X*C (b i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem direction_eq (a b : M4 R) :
    (SmallDet.det4 (affine a b)).derivative.eval 0=direction a b := by
  norm_num [direction,affine,replaceColumn,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ,
    derivative_add,derivative_sub,derivative_mul,derivative_C,derivative_X,
    eval_add,eval_sub,eval_mul,eval_C,eval_X] <;> ring

namespace Cross
open CrossRuling
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

def pencil (o : Fin 2) (c d : F) : M 8 :=
  (rightRef o).r+d • (rightRef o).u-((leftRef o).r+c • (leftRef o).u)

def dc (o : Fin 2) (c d : F) : F :=
  direction (block (pencil o c d) 0) (block (-(leftRef o).u) 0)-
  direction (block (pencil o c d) 1) (block (-(leftRef o).u) 1)

def dd (o : Fin 2) (c d : F) : F :=
  direction (block (pencil o c d) 0) (block (rightRef o).u 0)-
  direction (block (pencil o c d) 1) (block (rightRef o).u 1)

def boundaryJac (o : Fin 2) (c d : F) : F :=
  dc o c d*OddJet.em o-dd o c d*OddJet.el o

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem graph_roots_simple : ∀ o : Fin 2, 2*ell o+cg≠0 := by
  intro o
  fin_cases o <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem points_simple : ∀ o : Fin 2, ∀ i : Fin 20,
    dd o (points o i).1 (points o i).2≠0 := by
  intro o i
  fin_cases o <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem boundary_transverse : ∀ o i : Fin 2,
    boundaryJac o (OddJet.boundaryPoints o i).1 (OddJet.boundaryPoints o i).2≠0 := by
  intro o i
  fin_cases o <;> fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem diagonal_simple : ∀ o : Fin 2, dd o (ell o/A) (mu o/A)≠0 := by
  intro o
  fin_cases o <;> decide +kernel

end Cross

namespace Odd
open OddRuling
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

def pencil (c d : F) : M 8 :=
  rightRef.r+d • rightRef.u-(leftRef.r+c • leftRef.u)

def dc (c d : F) : F :=
  direction (block (pencil c d) 0) (block (-leftRef.u) 0)-
  direction (block (pencil c d) 1) (block (-leftRef.u) 1)

def dd (c d : F) : F :=
  direction (block (pencil c d) 0) (block rightRef.u 0)-
  direction (block (pencil c d) 1) (block rightRef.u 1)

def boundaryJac (c d : F) : F := dc c d*OddRuling.em-dd c d*OddRuling.el

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem points_simple : ∀ i : Fin 12,
    dd (points i).1 (points i).2≠0 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem boundary_transverse : ∀ i : Fin 2,
    boundaryJac (boundaryPoints i).1 (boundaryPoints i).2≠0 := by
  intro i
  fin_cases i <;> decide +kernel

end Odd
end Brent.Paper2.Nonlinear.SampleTransversality
