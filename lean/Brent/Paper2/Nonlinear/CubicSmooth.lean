import Brent.Paper2.Residual.ModularMinor
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic
import Brent.Paper2.Closure
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Exact projective smoothness certificate for the primitive
receiving cubic at the actual u=0 specialization. The degree-four
Macaulay matrix is constructed from the three genuine derivatives.
A unit 15-row minor rules out every nonzero common zero in every
characteristic-zero field extension, not just rational points. -/
namespace Brent.Paper2.Nonlinear.CubicSmooth
open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def cubic {R : Type*} [CommRing R] (a b w : R) : R :=
  -1607089287375*a^3-13903899211395*a^2*b+1276753941450*a^2*w+
    147761176637763*a*b^2+18770247176148*a*b*w+71733449125*a*w^2-
    29168357274225*b^3-3830261824350*b^2*w+4517682527475*b*w^2

def exp2 : Fin 6 → Fin 3 → Nat :=
  ![![0,0,2],![0,1,1],![0,2,0],![1,0,1],![1,1,0],![2,0,0]]
def exp4 : Fin 15 → Fin 3 → Nat :=
  ![![0,0,4],![0,1,3],![0,2,2],![0,3,1],![0,4,0],
    ![1,0,3],![1,1,2],![1,2,1],![1,3,0],
    ![2,0,2],![2,1,1],![2,2,0],![3,0,1],![3,1,0],![4,0,0]]

def partials : Fin 3 → Fin 6 → Int :=
  ![![71733449125,18770247176148,147761176637763,
      2553507882900,-27807798422790,-4821267862125],
    ![4517682527475,-7660523648700,-87505071822675,
      18770247176148,295522353275526,-13903899211395],
    ![0,9035365054950,-3830261824350,143466898250,
      18770247176148,1276753941450]]

def monomial {R : Type*} [CommRing R] (x : Fin 3 → R) (e : Fin 3 → Nat) : R :=
  x 0^e 0*x 1^e 1*x 2^e 2

def partialDerivative {R : Type*} [CommRing R] (x : Fin 3 → R) (i : Fin 3) : R :=
  ∑ j : Fin 6,(partials i j : R)*monomial x (exp2 j)

def colPartial (j : Fin 18) : Fin 3 := Fin.ofNat 3 (j.val/6)
def colMon (j : Fin 18) : Fin 6 := Fin.ofNat 6 j.val

def macaulay : Matrix (Fin 15) (Fin 18) Int :=
  fun i j => ∑ k : Fin 6,
    if ∀ l : Fin 3, exp4 i l=exp2 (colMon j) l+exp2 k l
    then partials (colPartial j) k else 0

def columns : Fin 15 → Fin 18 :=
  ![0,1,2,3,4,5,6,7,8,9,10,12,13,14,15]
def minor : Matrix (Fin 15) (Fin 15) Int :=
  macaulay.submatrix id columns

abbrev F := ZMod 3943
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
def minorF : Matrix (Fin 15) (Fin 15) F := minor.map (Int.castRingHom F)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries : ∀ i j : Fin 15,
    (Residual.InverseReplay.inverse minorF*minorF) i j=
      (1 : Matrix (Fin 15) (Fin 15) F) i j := by decide +kernel

theorem minor_nonzero : minor.det≠0 := by
  apply Residual.ModularMinor.det_int_ne_zero_of_modular (p:=3943)
  exact Residual.InverseReplay.det_nonzero _ (Matrix.ext inverse_entries)

theorem minor_nonzero_cast {K : Type*} [Field K] [CharZero K] :
    (minor.map (Int.castRingHom K)).det≠0 := by
  rw [← RingHom.mapMatrix_apply, ← (Int.castRingHom K).map_det]
  change (minor.det : K) ≠ 0
  exact_mod_cast minor_nonzero

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem eval_column {K : Type*} [Field K] [CharZero K]
    (x : Fin 3 → K) (j : Fin 18) :
    (∑ i : Fin 15,(macaulay i j : K)*monomial x (exp4 i))=
      partialDerivative x (colPartial j)*monomial x (exp2 (colMon j)) := by
  fin_cases j <;>
    norm_num [macaulay,monomial,partialDerivative,partials,exp2,exp4,colPartial,colMon,
      Fin.sum_univ_succ,Fin.forall_fin_succ,Fin.ofNat,
      Matrix.cons_val_two] <;> ring

/-- No nonzero projective singular point, over any characteristic
zero field. Euler's equation is not needed: the three derivatives
alone already force all coordinates to vanish. -/
theorem no_singular {K : Type*} [Field K] [CharZero K]
    (x : Fin 3 → K) (hx : ∀ i,partialDerivative x i=0) : x=0 := by
  let M := (minor.map (Int.castRingHom K)).transpose
  let v : Fin 15 → K := fun i => monomial x (exp4 i)
  have h : M.mulVec v=0 := by
    funext j
    change (∑ i : Fin 15,(macaulay i (columns j) : K)*monomial x (exp4 i))=0
    rw [eval_column,hx,zero_mul]
  have hd : IsUnit M.det := by
    change IsUnit ((minor.map (Int.castRingHom K)).transpose.det)
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr minor_nonzero_cast
  have hv := Closure.mulVec_zero_of_unit_det M hd v h
  have h0 : x 0^4=0 := by
    simpa [v,monomial,exp4] using congrFun hv 14
  have h1 : x 1^4=0 := by
    simpa [v,monomial,exp4] using congrFun hv 4
  have h2 : x 2^4=0 := by
    simpa [v,monomial,exp4] using congrFun hv 0
  funext i
  fin_cases i
  · exact pow_eq_zero h0
  · exact pow_eq_zero h1
  · exact pow_eq_zero h2

theorem graph_diagonal : cubic (0 : Rat) (1/3) 1=0 := by norm_num [cubic]
theorem origin : cubic (0 : Rat) 0 1=0 := by norm_num [cubic]

end Brent.Paper2.Nonlinear.CubicSmooth
