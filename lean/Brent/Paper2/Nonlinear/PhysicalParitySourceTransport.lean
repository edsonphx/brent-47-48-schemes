import Brent.Paper2.Nonlinear.ParityGaugeAlgebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The physical parity involution exchanges the original odd source
pencils with the even pencils of the involuted graph. The row and
column signs are the same fixed involutive gauges for both donors
and receivers. The polynomial H blocks are not expanded: only the
eight original graph coordinates and the reflection factors are
transported by scalar identities.

These are identities at an arbitrary physical source on its given
denominator open, not identities at a rational or modular sample.
-/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {F : Type*} [Field F] [CharZero F]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The original two even Eraw rows at the transformed source are
exactly the original two odd rows, before the column signs. -/
theorem Eraw_parity (b : Base F) (u : UnitOpen b)
    (h : Fin 2) (j : Fin 4) :
    Eraw (parityInvolution b) (parityEvenIndex h) j =
      Eraw b (parityOddIndex h) j := by
  have hwz : -b.z - b.w ≠ 0 := by
    rw [show -b.z - b.w = -(b.w+b.z) by ring]
    exact neg_ne_zero.mpr u.wz
  have hzw : b.z+b.w ≠ 0 := by simpa only [add_comm] using u.wz
  fin_cases h <;> fin_cases j <;>
    norm_num [Eraw, parityEvenIndex, parityOddIndex, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.head_fin_const,
      parityInvolution_f b u.z1, parityInvolution_G b u.z1,
      parityInvolution_W b u.z1, parityInvolution_L b u.z1,
      parityInvolution_z1 b u.z1, parityInvolution_z2 b u.z1,
      parityInvolution_wz] <;>
    simp only [parityInvolution, neg_sq] <;>
    field_simp [u.A, u.T, u.A1, u.k, u.w, u.wz, hwz, hzw, u.z1, u.z2, u.G] <;>
    ring
  -- The initial denominator pass normalizes the remaining sum only afterwards.
  all_goals field_simp [hwz, hzw, u.wz] <;> ring

private theorem parity_sign_product (j : Fin 4) :
    (parityLeftSign j : F) * parityRightSign j = columnSign j := by
  fin_cases j <;> norm_num [parityLeftSign, parityRightSign, columnSign]

theorem E_parity (b : Base F) (u : UnitOpen b) (h : Fin 2) (j : Fin 4) :
    E b (parityOddIndex h) j =
      columnSign j * E (parityInvolution b) (parityEvenIndex h) j := by
  have ho : ¬ (parityOddIndex h).val < 2 := by
    fin_cases h <;> decide
  have he : (parityEvenIndex h).val < 2 := by
    fin_cases h <;> decide
  simp only [E, if_neg ho, if_pos he, Eraw_parity b u, mul_one]
  exact mul_comm _ _

theorem reflectScale_parity (b : Base F) (j : Fin 4) :
    reflectScale (parityInvolution b) j = columnSign j * reflectScale b j := by
  fin_cases j <;>
    simp [reflectScale, parityInvolution, columnSign, k, neg_sq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, neg_mul, mul_neg, div_neg] <;> ring

private theorem reflection_ratio_parity (b : Base F) (u : UnitOpen b) :
    ((parityInvolution b).z + 2) / (parityInvolution b).z =
      -((b.z + 2) / b.z) := by
  rw [parityInvolution_z2 b u.z1]
  change ((b.z+2)/(b.z+1))/(-b.z/(b.z+1))=_
  field_simp [u.z, u.z1] <;> ring

private theorem pair_even_parity (h : Fin 2) :
    pair (parityEvenIndex h) = parityEvenIndex (1-h) := by
  fin_cases h <;> rfl

private theorem pair_odd_parity (h : Fin 2) :
    pair (parityOddIndex h) = parityOddIndex (1-h) := by
  fin_cases h <;> rfl

/-- Transport of the original reflected E rows; the sign of the
Möbius reflection ratio is canceled by the odd-row sign. -/
theorem Eprime_parity (b : Base F) (u : UnitOpen b) (h : Fin 2) (j : Fin 4) :
    Eprime b (parityOddIndex h) j =
      columnSign j * Eprime (parityInvolution b) (parityEvenIndex h) j := by
  have ho : ¬ (parityOddIndex h).val < 2 := by
    fin_cases h <;> decide
  have he : (parityEvenIndex h).val < 2 := by
    fin_cases h <;> decide
  have hp : ((parityOddIndex h).val % 2 = 0) ↔
      ((parityEvenIndex h).val % 2 = 0) := by
    fin_cases h <;> decide
  simp only [Eprime, if_neg ho, if_pos he, pair_even_parity, pair_odd_parity,
    Eraw_parity b u, reflectScale_parity, reflection_ratio_parity b u]
  rw [show (parityInvolution b).A = b.A from rfl]
  by_cases hh : (parityEvenIndex h).val % 2 = 0
  · simp only [if_pos hh, if_pos (hp.mpr hh)]
    fin_cases j <;> norm_num [columnSign] <;> ring
  · simp only [if_neg hh, if_neg (fun h' => hh (hp.mp h'))]
    fin_cases j <;> norm_num [columnSign] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The large H0 and H1 coefficient polynomials need not be
re-expanded: they depend only on A,T,s,r, and their prescribed odd
signs account exactly for the sign of the source denominator. -/
theorem H_parity (b : Base F) (h : Fin 2) (i j : Fin 4) :
    H b (parityOddIndex h) i j =
      parityLeftSign i * H (parityInvolution b) (parityEvenIndex h) i j *
        parityRightSign j := by
  have h0 : H0 (parityInvolution b) = H0 (flipT b) := rfl
  have h1 : H1 (parityInvolution b) = H1 (flipT b) := rfl
  have hs : ∀ i j : Fin 4,
      (oddSign i j : F) * columnSign j = -(parityLeftSign i * parityRightSign j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [oddSign, columnSign, parityLeftSign, parityRightSign, Fin.ext_iff]
  fin_cases h
  · change (oddSign i j * columnSign j * H0 (flipT b) i j) / sourceDen b =
      parityLeftSign i * (H0 (parityInvolution b) i j / sourceDen (parityInvolution b)) *
        parityRightSign j
    rw [hs, h0, parityInvolution_sourceDen, div_neg]
    ring
  · change (oddSign i j * columnSign j * H1 (flipT b) i j) / sourceDen b =
      parityLeftSign i * (H1 (parityInvolution b) i j / sourceDen (parityInvolution b)) *
        parityRightSign j
    rw [hs, h1, parityInvolution_sourceDen, div_neg]
    ring

private theorem sub_diag_parity (A B : M4 (K := F)) (e f : Fin 4 → F)
    (hA : ∀ i j, A i j = parityLeftSign i * B i j * parityRightSign j)
    (he : ∀ j, e j = columnSign j * f j) (i j : Fin 4) :
    (A-diag e) i j = parityLeftSign i * (B-diag f) i j * parityRightSign j := by
  by_cases hij : i=j
  · subst j
    simp only [Matrix.sub_apply, diag, if_pos rfl, if_true, hA, he]
    rw [← parity_sign_product i]
    ring
  · simp only [Matrix.sub_apply, diag, if_neg hij, sub_zero, hA]

theorem donor_parity_entry (b : Base F) (u : UnitOpen b)
    (h : Fin 2) (i j : Fin 4) :
    donor b (parityOddIndex h) i j =
      parityLeftSign i * donor (parityInvolution b) (parityEvenIndex h) i j *
        parityRightSign j :=
  sub_diag_parity _ _ _ _ (H_parity b h) (E_parity b u h) i j

theorem receiver_parity_entry (b : Base F) (u : UnitOpen b)
    (h : Fin 2) (i j : Fin 4) :
    receiver b (parityOddIndex h) i j =
      parityLeftSign i * receiver (parityInvolution b) (parityEvenIndex h) i j *
        parityRightSign j := by
  have hs :
      (if (parityOddIndex h).val%2=0 then (1:F) else -b.A⁻¹) =
      (if (parityEvenIndex h).val%2=0 then (1:F) else
        -(parityInvolution b).A⁻¹) := by
    fin_cases h <;> rfl
  simp only [receiver, hs, pair_odd_parity, pair_even_parity,
    Matrix.smul_apply, smul_eq_mul]
  rw [sub_diag_parity _ _ _ _ (H_parity b (1-h)) (Eprime_parity b u (1-h)) i j]
  ring

private theorem swap_column_mod (j : Fin 8) :
    (Fin.ofNat 4 (parityColumnSwap j).val : Fin 4) = Fin.ofNat 4 j.val := by
  fin_cases j <;> rfl

private theorem swap_column_grade (h : Fin 2) (i j : Fin 8) :
    ((i.val/4+j.val/4)%2=(parityOddIndex h).val/2) ↔
    ((i.val/4+(parityColumnSwap j).val/4)%2=(parityEvenIndex h).val/2) := by
  fin_cases h <;> fin_cases i <;> fin_cases j <;> decide

/-- Assemble the eight-dimensional identity without expanding a
single matrix product into its eight-term entry sum. -/
theorem graded_parity_transport
    (B : Base F → Fin 4 → M4 (K := F))
    (cov : ∀ (b : Base F), UnitOpen b → ∀ (h : Fin 2) (i j : Fin 4),
      B b (parityOddIndex h) i j =
        parityLeftSign i * B (parityInvolution b) (parityEvenIndex h) i j *
          parityRightSign j)
    (b : Base F) (u : UnitOpen b) (h : Fin 2) :
    graded b (parityOddIndex h) B =
      parityLeftGauge * graded (parityInvolution b) (parityEvenIndex h) B *
        parityRightGauge := by
  ext i j
  rw [mul_parityRightGauge, parityLeftGauge, Matrix.diagonal_mul]
  have hg := swap_column_grade h i j
  by_cases hs : (i.val/4+j.val/4)%2=(parityOddIndex h).val/2
  · simp only [graded, if_pos hs, if_pos (hg.mp hs), swap_column_mod]
    by_cases hi : i.val<4
    · simp only [if_pos hi]
      exact cov b u h _ _
    · simp only [if_neg hi, ← parityInvolution_flip]
      exact cov (flip b) u.flip h _ _
  · simp only [graded, if_neg hs, if_neg (fun h' => hs (hg.mpr h')),
      mul_zero, zero_mul]

/-- Exact odd donor covariance, with the original left gauge
and original column parity permutation. -/
theorem D_odd_parity (b : Base F) (u : UnitOpen b) (h : Fin 2) :
    D b (parityOddIndex h) =
      parityLeftGauge * D (parityInvolution b) (parityEvenIndex h) *
        parityRightGauge :=
  graded_parity_transport donor donor_parity_entry b u h

/-- The receiver has exactly the same gauges as the donor,
including its reflected graph term. -/
theorem R_odd_parity (b : Base F) (u : UnitOpen b) (h : Fin 2) :
    R b (parityOddIndex h) =
      parityLeftGauge * R (parityInvolution b) (parityEvenIndex h) *
        parityRightGauge :=
  graded_parity_transport receiver receiver_parity_entry b u h

/-- Reverse the transport to exchange the even source pencils
with the odd ones. No new denominator hypotheses are needed. -/
theorem D_even_parity (b : Base F) (u : UnitOpen b) (h : Fin 2) :
    D b (parityEvenIndex h) =
      parityLeftGauge * D (parityInvolution b) (parityOddIndex h) *
        parityRightGauge := by
  have he := D_odd_parity (parityInvolution b) u.parityInvolution h
  rw [parityInvolution_twice b u.z1] at he
  exact parity_matrix_reverse _ _ he

theorem R_even_parity (b : Base F) (u : UnitOpen b) (h : Fin 2) :
    R b (parityEvenIndex h) =
      parityLeftGauge * R (parityInvolution b) (parityOddIndex h) *
        parityRightGauge := by
  have he := R_odd_parity (parityInvolution b) u.parityInvolution h
  rw [parityInvolution_twice b u.z1] at he
  exact parity_matrix_reverse _ _ he

end Brent.Paper2.Nonlinear.PhysicalSource
