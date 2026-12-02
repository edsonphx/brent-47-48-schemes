import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.Separable

/-! Exact certificates for the characteristic polynomial of a square
matrix and for its separability, by finite matrix identities only.

If the Krylov matrix of `G` at `v` has a left inverse, no nonzero
polynomial of degree below `n` kills `G`. A monic degree-`n` polynomial
`q` killing `G` is then the characteristic polynomial. If moreover
`s(G) q'(G) = 1`, the division of `s q' - 1` by `q` is exact, which is
a Bezout identity for `q` and `q'`. Every hypothesis is a matrix
equality that can be decided entrywise over the rationals. -/
namespace Brent.Formal.KrylovSpectrum

open Polynomial Matrix
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

/-- Column `i` is `G ^ i * v`. -/
def krylov (G : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  fun j i => (G ^ (i : ℕ) *ᵥ v) j

theorem aeval_mulVec (G : Matrix (Fin n) (Fin n) K) (v : Fin n → K)
    {r : K[X]} (hr : r.natDegree < n) :
    aeval G r *ᵥ v = krylov G v *ᵥ (fun i : Fin n => r.coeff i) := by
  rw [aeval_eq_sum_range' hr, Finset.sum_range]
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, krylov, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))

/-- A left inverse of the Krylov matrix excludes annihilating
polynomials of small degree. -/
theorem eq_zero_of_aeval {G : Matrix (Fin n) (Fin n) K} {v : Fin n → K}
    {Kinv : Matrix (Fin n) (Fin n) K} (hK : Kinv * krylov G v = 1)
    {r : K[X]} (hr : r.natDegree < n) (h : aeval G r = 0) : r = 0 := by
  have hc : krylov G v *ᵥ (fun i : Fin n => r.coeff i) = 0 := by
    rw [← aeval_mulVec G v hr, h, Matrix.zero_mulVec]
  have hc' : (fun i : Fin n => r.coeff i) = 0 := by
    calc (fun i : Fin n => r.coeff i)
        = (Kinv * krylov G v) *ᵥ (fun i : Fin n => r.coeff i) := by
          rw [hK, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
  ext m
  rw [Polynomial.coeff_zero]
  by_cases hm : m < n
  · exact congrFun hc' ⟨m, hm⟩
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr (not_lt.mp hm))

private theorem ne_one_of_natDegree {q : K[X]} (hn : 0 < n) (hdeg : q.natDegree = n) :
    q ≠ 1 := by
  intro h
  rw [h, natDegree_one] at hdeg
  omega

/-- Remainders of polynomials killing `G` vanish. -/
theorem modByMonic_eq_zero {G : Matrix (Fin n) (Fin n) K} {v : Fin n → K}
    {Kinv : Matrix (Fin n) (Fin n) K} (hK : Kinv * krylov G v = 1) (hn : 0 < n)
    {q : K[X]} (hq : q.Monic) (hdeg : q.natDegree = n) (hqG : aeval G q = 0)
    {p : K[X]} (hp : aeval G p = 0) : p %ₘ q = 0 := by
  have hr : aeval G (p %ₘ q) = 0 := by
    have h := congrArg (aeval G) (modByMonic_add_div p q)
    rw [map_add, map_mul, hqG, zero_mul, add_zero, hp] at h
    exact h
  refine eq_zero_of_aeval hK ?_ hr
  rw [← hdeg]
  exact natDegree_modByMonic_lt _ hq (ne_one_of_natDegree hn hdeg)

/-- The characteristic polynomial is any monic annihilator of degree `n`. -/
theorem charpoly_eq {G : Matrix (Fin n) (Fin n) K} {v : Fin n → K}
    {Kinv : Matrix (Fin n) (Fin n) K} (hK : Kinv * krylov G v = 1) (hn : 0 < n)
    {q : K[X]} (hq : q.Monic) (hdeg : q.natDegree = n) (hqG : aeval G q = 0) :
    G.charpoly = q := by
  have hz := modByMonic_eq_zero hK hn hq hdeg hqG (Matrix.aeval_self_charpoly G)
  have hdvd : q ∣ G.charpoly := (modByMonic_eq_zero_iff_dvd hq).mp hz
  refine eq_of_monic_of_dvd_of_natDegree_le hq (Matrix.charpoly_monic G) hdvd ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg]

/-- Simple spectrum from an inverse of `q'(G)` that is a polynomial in `G`. -/
theorem separable_of_inverse {G : Matrix (Fin n) (Fin n) K} {v : Fin n → K}
    {Kinv : Matrix (Fin n) (Fin n) K} (hK : Kinv * krylov G v = 1) (hn : 0 < n)
    {q : K[X]} (hq : q.Monic) (hdeg : q.natDegree = n) (hqG : aeval G q = 0)
    {s : K[X]} (hs : aeval G s * aeval G (derivative q) = 1) :
    G.charpoly.Separable := by
  rw [charpoly_eq hK hn hq hdeg hqG]
  have ht : aeval G (s * derivative q - 1) = 0 := by
    rw [map_sub, map_mul, hs, map_one, sub_self]
  have hz := modByMonic_eq_zero hK hn hq hdeg hqG ht
  obtain ⟨w, hw⟩ := (modByMonic_eq_zero_iff_dvd hq).mp hz
  refine (separable_def' q).mpr ⟨-w, s, ?_⟩
  linear_combination hw

end Brent.Formal.KrylovSpectrum
