import Brent.Paper2.Early.Invariants
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The two generic steps in the proof of Theorem `thm:lwh` (paper.tex, lines 159-166)

1. Determinant invariant. "Choose a set `H` of four term indices. Take in each
   mode the coefficient of the square-free degree-four monomial in
   `det (∑_{s ∈ H} x_s X_{s,m})` and multiply the three coefficients. The
   resulting polynomial is invariant because basis determinants and layer
   rescalings cancel." `invariant_act` proves this for every monomial `μ`
   (the square-free monomial is one case) under the action `Invariants.act`
   with `∏_m λ_{s,m} = 1`.

2. Lattice argument. "If the conjugated loops are integral, ... `G_m^{-1} R^4`
   is stable under all matrix units. Such a lattice is homothetic to `R^4`, as
   the matrix units show by extracting and comparing the four coordinate
   ideals." `coordIdeal_eq` and `mem_iff_coord` extract and compare the
   coordinate ideals for any submodule stable under the matrix units
   `E_ab : v ↦ Pi.single a (v b)`. `mem_iff_homothetic` concludes
   `L = c • R^n` once the common coordinate ideal is `R c`; over the discrete
   valuation ring of the paper a finitely generated nonzero fractional ideal is
   principal, which is the only input taken as a hypothesis here.
-/
namespace Brent.Paper2.Early.LwhInvariants
open MvPolynomial Matrix
open scoped BigOperators

section Determinant

variable {R n ι : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The pencil `∑_{s ∈ H} x_s Y_s` over the polynomial ring in the `x_s`. -/
noncomputable def pencil (Y : ι → Matrix n n R) (H : Finset ι) :
    Matrix n n (MvPolynomial ι R) :=
  ∑ s ∈ H, (X s : MvPolynomial ι R) • (Y s).map C

/-- The coefficient of the monomial `μ` in `det (∑_{s ∈ H} x_s Y_s)`. -/
noncomputable def coef (μ : ι →₀ ℕ) (Y : ι → Matrix n n R) (H : Finset ι) : R :=
  coeff μ (pencil Y H).det

/-- The product of the three mode coefficients. -/
noncomputable def invariant (μ : ι →₀ ℕ) (H : Finset ι) (Xt : ι → Fin 3 → Matrix n n R) : R :=
  ∏ m : Fin 3, coef μ (fun s => Xt s m) H

/-- Substituting `x_s ↦ λ_s x_s` multiplies the coefficient of `μ` by `λ^μ`. -/
theorem coeff_bind_scale (l : ι → R) (μ : ι →₀ ℕ) (p : MvPolynomial ι R) :
    coeff μ (bind₁ (fun s => C (l s) * X s) p) = (μ.prod fun s e => l s ^ e) * coeff μ p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    have h : bind₁ (fun s => C (l s) * X s) (monomial d a) =
        C a * (C (∏ i ∈ d.support, l i ^ d i) * monomial d (1 : R)) := by
      rw [bind₁_monomial, ← prod_X_pow_eq_monomial, map_prod, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [h, coeff_C_mul, coeff_C_mul, coeff_monomial, coeff_monomial]
    split_ifs with hd
    · subst hd
      unfold Finsupp.prod
      ring
    · simp
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

theorem pencil_scale (l : ι → R) (Y : ι → Matrix n n R) (H : Finset ι) :
    pencil (fun s => l s • Y s) H = (pencil Y H).map (bind₁ fun s => C (l s) * X s) := by
  ext i j
  simp only [pencil, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul, bind₁_X_right, bind₁_C_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem pencil_conj (A B : Matrix n n R) (Y : ι → Matrix n n R) (H : Finset ι) :
    pencil (fun s => A * Y s * B) H = A.map C * pencil Y H * B.map C := by
  unfold pencil
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul]

/-- One mode: the basis determinants and the layer rescalings factor out. -/
theorem coef_act_mode (G : Fin 3 → (Matrix n n R)ˣ) (l : ι → Fin 3 → R) (μ : ι →₀ ℕ)
    (H : Finset ι) (Xt : ι → Fin 3 → Matrix n n R) (m : Fin 3) :
    coef μ (fun s => Invariants.act G l Xt s m) H =
      (G m : Matrix n n R).det * (↑(G (m + 1))⁻¹ : Matrix n n R).det *
        (μ.prod fun s e => l s m ^ e) * coef μ (fun s => Xt s m) H := by
  have h1 : pencil (fun s => l s m • ((G m : Matrix n n R) * Xt s m * ↑(G (m + 1))⁻¹)) H =
      ((G m : Matrix n n R).map C * pencil (fun s => Xt s m) H *
        (↑(G (m + 1))⁻¹ : Matrix n n R).map C).map (bind₁ fun s => C (l s m) * X s) := by
    rw [← pencil_conj]
    exact pencil_scale (fun s => l s m) _ H
  have hdet : ∀ N : Matrix n n (MvPolynomial ι R),
      (N.map (bind₁ fun s => C (l s m) * X s)).det = bind₁ (fun s => C (l s m) * X s) N.det :=
    fun N => by rw [AlgHom.map_det]; rfl
  have hmapC : ∀ A : Matrix n n R, (A.map (C : R →+* MvPolynomial ι R)).det = C A.det :=
    fun A => by rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have e : ∀ x : MvPolynomial ι R,
      C (G m : Matrix n n R).det * x * C (↑(G (m + 1))⁻¹ : Matrix n n R).det =
        C ((G m : Matrix n n R).det * (↑(G (m + 1))⁻¹ : Matrix n n R).det) * x :=
    fun x => by rw [map_mul]; ring
  show coeff μ (pencil (fun s => l s m • ((G m : Matrix n n R) * Xt s m *
    ↑(G (m + 1))⁻¹)) H).det = _
  rw [h1, hdet, Matrix.det_mul, Matrix.det_mul, hmapC, hmapC]
  simp only [map_mul, bind₁_C_right]
  rw [e, coeff_C_mul, coeff_bind_scale]
  unfold coef
  ring

private theorem cancel {a0 b0 a1 b1 a2 b2 p0 p1 p2 c0 c1 c2 : R}
    (h0 : a0 * b0 = 1) (h1 : a1 * b1 = 1) (h2 : a2 * b2 = 1) (hp : p0 * p1 * p2 = 1) :
    a0 * b1 * p0 * c0 * (a1 * b2 * p1 * c1) * (a2 * b0 * p2 * c2) = c0 * c1 * c2 := by
  calc
    _ = (a0 * b0) * (a1 * b1) * (a2 * b2) * (p0 * p1 * p2) * (c0 * c1 * c2) := by ring
    _ = _ := by rw [h0, h1, h2, hp]; ring

/-- The product of the three mode coefficients is invariant under the
connected group: basis determinants and layer rescalings cancel. -/
theorem invariant_act (G : Fin 3 → (Matrix n n R)ˣ) (l : ι → Fin 3 → R)
    (hl : ∀ s, ∏ m, l s m = 1) (μ : ι →₀ ℕ) (H : Finset ι)
    (Xt : ι → Fin 3 → Matrix n n R) :
    invariant μ H (Invariants.act G l Xt) = invariant μ H Xt := by
  have hd : ∀ m, (G m : Matrix n n R).det * (↑(G m)⁻¹ : Matrix n n R).det = 1 := fun m => by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hP : (μ.prod fun s e => l s 0 ^ e) * (μ.prod fun s e => l s 1 ^ e) *
      (μ.prod fun s e => l s 2 ^ e) = 1 := by
    unfold Finsupp.prod
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun s _ => ?_
    have h := hl s
    rw [Fin.prod_univ_three] at h
    rw [← mul_pow, ← mul_pow, h, one_pow]
  unfold invariant
  rw [Fin.prod_univ_three, Fin.prod_univ_three, coef_act_mode, coef_act_mode, coef_act_mode]
  exact cancel (hd 0) (hd 1) (hd 2) hP

end Determinant

section Lattice

variable {R K n : Type*} [CommRing R] [CommRing K] [Algebra R K] [DecidableEq n]

/-- Stability under every matrix unit `E_ab`, which sends `v` to `v_b e_a`. -/
def UnitStable (L : Submodule R (n → K)) : Prop :=
  ∀ a b : n, ∀ v ∈ L, Pi.single a (v b) ∈ L

/-- The `a`-th coordinate ideal `{x | x e_a ∈ L}`. -/
def coordIdeal (L : Submodule R (n → K)) (a : n) : Submodule R K :=
  L.comap (LinearMap.single R (fun _ : n => K) a)

theorem mem_coordIdeal {L : Submodule R (n → K)} {a : n} {x : K} :
    x ∈ coordIdeal L a ↔ Pi.single a x ∈ L := by
  rw [coordIdeal, Submodule.mem_comap, LinearMap.single_apply]

theorem coord_mem {L : Submodule R (n → K)} (h : UnitStable L) {v : n → K} (hv : v ∈ L)
    (a b : n) : v b ∈ coordIdeal L a :=
  mem_coordIdeal.mpr (h a b v hv)

theorem coordIdeal_le {L : Submodule R (n → K)} (h : UnitStable L) (a b : n) :
    coordIdeal L b ≤ coordIdeal L a := by
  intro x hx
  rw [mem_coordIdeal] at hx ⊢
  have := h a b _ hx
  rwa [Pi.single_eq_same] at this

/-- The matrix units identify all coordinate ideals. -/
theorem coordIdeal_eq {L : Submodule R (n → K)} (h : UnitStable L) (a b : n) :
    coordIdeal L a = coordIdeal L b :=
  le_antisymm (coordIdeal_le h b a) (coordIdeal_le h a b)

/-- A matrix-unit-stable lattice is the full product of one coordinate ideal. -/
theorem mem_iff_coord [Fintype n] {L : Submodule R (n → K)} (h : UnitStable L) (a0 : n)
    (v : n → K) : v ∈ L ↔ ∀ b, v b ∈ coordIdeal L a0 := by
  constructor
  · intro hv b
    exact coord_mem h hv a0 b
  · intro hv
    have hsum : (∑ b, Pi.single b (v b)) = v := by
      ext i
      simp
    rw [← hsum]
    refine L.sum_mem fun b _ => ?_
    exact mem_coordIdeal.mp (coordIdeal_le h b a0 (hv b))

/-- Homothety: if the common coordinate ideal is `R c`, then `L = c • R^n`. -/
theorem mem_iff_homothetic [Fintype n] {L : Submodule R (n → K)} (h : UnitStable L) (a0 : n)
    (c : K) (hc : coordIdeal L a0 = Submodule.span R {c}) (v : n → K) :
    v ∈ L ↔ ∃ r : n → R, v = fun b => r b • c := by
  rw [mem_iff_coord h a0, hc]
  simp only [Submodule.mem_span_singleton]
  constructor
  · intro hv
    choose r hr using hv
    exact ⟨r, funext fun b => (hr b).symm⟩
  · rintro ⟨r, rfl⟩ b
    exact ⟨r b, rfl⟩

end Lattice

end Brent.Paper2.Early.LwhInvariants
