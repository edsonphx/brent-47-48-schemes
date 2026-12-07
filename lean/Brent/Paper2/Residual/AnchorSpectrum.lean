import Brent.Paper2.Residual.RationalAnchorCyclicData
import Brent.Formal.KrylovSpectrum

/-! The two generators of the relative pair chart at the rational u=1
anchor have simple spectrum. This is the marked input "the discriminant
of G is a unit at the anchor" of the off-shell pencil lemma.

The certificate is exact and rational. A fixed vector is cyclic (its
Krylov matrix has a checked left inverse), the monic annihilator `q`
is read from that Krylov basis, and `q'(G)` has a checked inverse that
is a polynomial in `G`. Everything is decided entrywise over Q; no
modular reduction or floating-point root finding is used. -/
namespace Brent.Paper2.Residual.AnchorSpectrum

open scoped BigOperators
open Polynomial Matrix
open Brent.Formal.KrylovSpectrum
open Brent.Paper2.Nonlinear.Receiving (cache inv cache_eq)
open RationalAnchor (I M)

/-- The fixed probe vector. -/
def probe : I → Rat := ![1, 2, 5, 11, 23, 47, 97, 197]

def G (g : Fin 2) : M := RationalAnchor.gen g

def kry (g : Fin 2) : M := cache (krylov (G g) probe)

def kryInv (g : Fin 2) : M := inv (kry g)

def powers (g : Fin 2) (k : Nat) : M := cache (G g ^ k)

/-- Coefficients of the monic annihilator in the Krylov basis. -/
def qc (g : Fin 2) : I → Rat := -(kryInv g *ᵥ (powers g 8 *ᵥ probe))

def qMat (g : Fin 2) : M :=
  cache (G g ^ 8 + ∑ i : I, qc g i • G g ^ (i : ℕ))

def dMat (g : Fin 2) : M :=
  cache (((8 : ℕ) : Rat) • G g ^ (8 - 1) +
    ∑ i : I, (qc g i * ((i : ℕ) : Rat)) • G g ^ ((i : ℕ) - 1))

/-- Coefficients of the inverse of q'(G), again in the Krylov basis. -/
def sc (g : Fin 2) : I → Rat := kryInv g *ᵥ (inv (dMat g) *ᵥ probe)

def sMat (g : Fin 2) : M := cache (∑ i : I, sc g i • G g ^ (i : ℕ))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem krylov_units : ∀ g : Fin 2, ∀ i j : I,
    (kryInv g * kry g) i j = (1 : M) i j := by
  intro g
  fin_cases g <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem annihilator : ∀ g : Fin 2, ∀ i j : I, qMat g i j = (0 : M) i j := by
  intro g
  fin_cases g <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem derivative_units : ∀ g : Fin 2, ∀ i j : I,
    (sMat g * dMat g) i j = (1 : M) i j := by
  intro g
  fin_cases g <;> decide +kernel

noncomputable def q (g : Fin 2) : Rat[X] :=
  X ^ 8 + ∑ i : I, C (qc g i) * X ^ (i : ℕ)

noncomputable def s (g : Fin 2) : Rat[X] :=
  ∑ i : I, C (sc g i) * X ^ (i : ℕ)

theorem q_monic (g : Fin 2) : (q g).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem q_natDegree (g : Fin 2) : (q g).natDegree = 8 := by
  rw [q, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

theorem aeval_q (g : Fin 2) : aeval (G g) (q g) = qMat g := by
  rw [qMat, cache_eq, q, map_add, map_sum, aeval_X_pow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.smul_def]

theorem aeval_derivative_q (g : Fin 2) :
    aeval (G g) (derivative (q g)) = dMat g := by
  rw [dMat, cache_eq, q, derivative_add, derivative_X_pow, derivative_sum,
    map_add, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.smul_def]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [derivative_C_mul_X_pow, map_mul, aeval_C, aeval_X_pow, Algebra.smul_def]

theorem aeval_s (g : Fin 2) : aeval (G g) (s g) = sMat g := by
  rw [sMat, cache_eq, s, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.smul_def]

theorem krylov_left (g : Fin 2) : kryInv g * krylov (G g) probe = 1 := by
  have h := Matrix.ext (krylov_units g)
  rwa [kry, cache_eq] at h

/-- The marked simple-spectrum input: both anchor generators have
separable characteristic polynomial over Q. -/
theorem anchor_separable (g : Fin 2) :
    (RationalAnchor.gen g).charpoly.Separable := by
  have hq : aeval (G g) (q g) = 0 := by
    rw [aeval_q]
    exact Matrix.ext (annihilator g)
  have hs : aeval (G g) (s g) * aeval (G g) (derivative (q g)) = 1 := by
    rw [aeval_s, aeval_derivative_q]
    exact Matrix.ext (derivative_units g)
  exact separable_of_inverse (krylov_left g) (by norm_num) (q_monic g)
    (q_natDegree g) hq hs

/-- The anchor characteristic polynomial is the certified `q`. -/
theorem anchor_charpoly (g : Fin 2) : (RationalAnchor.gen g).charpoly = q g := by
  have hq : aeval (G g) (q g) = 0 := by
    rw [aeval_q]
    exact Matrix.ext (annihilator g)
  exact charpoly_eq (krylov_left g) (by norm_num) (q_monic g) (q_natDegree g) hq

end Brent.Paper2.Residual.AnchorSpectrum
