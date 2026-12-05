import Brent.Paper2.Residual.ModularMinor
import Brent.Paper2.Residual.InverseReplay
import Brent.Paper2.Residual.GaussianInverseCorrectness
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

/- The minor table is checked against the original derivative minor. The
inverse table is a candidate witness whose product is checked below.
Total correctness then certifies the unchanged Gaussian inverse program;
there is no need to reduce that program to its complete output array. -/
private def minorValues : Matrix (Fin 15) (Fin 15) F :=
  ![
  ![3667,0,0,0,0,0,913,0,0,0,0,0,0,0,0],
  ![3197,3667,0,0,0,0,963,913,0,0,0,1826,0,0,0],
  ![3395,3197,3667,0,0,0,588,963,913,0,0,2453,1826,0,0],
  ![0,3395,3197,0,0,0,0,588,963,0,0,0,2453,1826,0],
  ![0,0,3395,0,0,0,0,0,588,0,0,0,0,2453,0],
  ![3622,0,0,3667,0,0,3197,0,0,913,0,3391,0,0,0],
  ![3578,3622,0,3197,3667,0,2847,3197,0,963,913,3197,3391,0,1826],
  ![0,3578,3622,3395,3197,0,0,2847,3197,588,963,0,3197,3391,2453],
  ![0,0,3578,0,3395,0,0,0,2847,0,588,0,0,3197,0],
  ![3393,0,0,3622,0,3667,1789,0,0,3197,0,1811,0,0,3391],
  ![0,3393,0,3578,3622,3197,0,1789,0,2847,3197,0,1811,0,3197],
  ![0,0,3393,0,3578,3395,0,0,1789,0,2847,0,0,1811,0],
  ![0,0,0,3393,0,3622,0,0,0,1789,0,0,0,0,1811],
  ![0,0,0,0,3393,3578,0,0,0,0,1789,0,0,0,0],
  ![0,0,0,0,0,3393,0,0,0,0,0,0,0,0,0]]

private def inverseValues : Array (Array F) :=
  #[
  #[3357,2251,2575,2863,2541,3007,1968,3648,1317,3773,2835,2574,1395,566,2085],
  #[1113,2238,2972,560,2886,2061,3019,146,1281,1035,2394,1731,1071,3849,3058],
  #[2722,3739,1940,3201,1208,3029,36,618,3187,2348,1163,526,2405,2977,2503],
  #[125,2304,65,1348,1915,2621,2768,3377,2148,2378,130,613,3089,3760,2733],
  #[2698,1313,3131,1026,3162,3602,928,1473,1695,505,188,3387,660,2093,1605],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1484],
  #[3131,1216,312,1699,3571,421,2249,3111,2605,523,3919,3771,927,1877,3675],
  #[1864,2640,370,1577,1350,47,2798,389,3434,20,396,2334,3649,2545,148],
  #[1531,653,3377,249,2932,413,2900,1153,1245,2071,2559,71,91,2903,1096],
  #[1291,425,23,3898,1330,2380,2300,83,3011,2648,3070,1567,1369,766,2471],
  #[3536,3875,1961,1067,3542,2324,12,206,3642,2097,1702,3188,2116,3458,27],
  #[1118,413,858,3448,1246,1437,1165,3102,2277,97,3818,3571,513,507,3856],
  #[1098,725,3527,1526,1804,542,3246,2475,1396,453,3538,2638,3775,3816,550],
  #[3165,3503,164,3425,3023,1817,2629,1101,383,1044,2895,2031,935,2787,3275],
  #[2710,3389,1913,1721,1961,178,232,2877,25,1357,756,2505,3544,1918,3884]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem minorF_values : minorF=minorValues := by decide +kernel

private def inverseWitness : Matrix (Fin 15) (Fin 15) F :=
  fun i j => (inverseValues.getD i.val #[]).getD j.val 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem inverseWitness_left : inverseWitness * minorF = 1 := by
  rw [minorF_values]
  apply Matrix.ext
  decide +kernel

theorem inverse_entries : ∀ i j : Fin 15,
    (Residual.InverseReplay.inverse minorF*minorF) i j=
      (1 : Matrix (Fin 15) (Fin 15) F) i j := by
  intro i j
  exact congrFun (congrFun
    (Residual.GaussianEliminationStages.inverse_mul_of_left_inverse
      minorF inverseWitness inverseWitness_left) i) j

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
