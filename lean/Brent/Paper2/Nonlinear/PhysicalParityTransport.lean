import Brent.Paper2.Nonlinear.FiniteOddBoundary
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! Actual parity of the finite boundary numerator and reference.
The odd support is encoded by anticommutation with the same parity
matrix used by CubicBalance.even_commute. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalParityTransport
open PhysicalSource CubicBalance ActualNumerators
open PhysicalReference
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def odd (A : M8 (K:=K)) : Prop :=
  parityMatrix*A= -(A*parityMatrix)

theorem odd_support (A : M8 (K:=K)) :
    odd A ↔ ∀ i j : Fin 8, i.val/4=j.val/4 → A i j=0 := by
  constructor
  · intro h i j hij
    have e := congrArg (fun M : M8 => M i j) h
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : i.val<4 <;> by_cases h2 : j.val<4
    · simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2] at e
      linear_combination e / 2
    · omega
    · omega
    · simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2] at e
      linear_combination -e / 2
  · intro h
    unfold odd
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    by_cases h1 : i.val<4 <;> by_cases h2 : j.val<4
    · have hz := h i j (by omega)
      simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2,hz]
    · simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2]
    · simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2]
    · have hz := h i j (by omega)
      simp [parityMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal,sign,h1,h2,hz]

theorem odd_add {A B : M8 (K:=K)} (ha : odd A) (hb : odd B) : odd (A+B) := by
  unfold odd at *
  rw [Matrix.mul_add,Matrix.add_mul,ha,hb,neg_add]

theorem odd_sub {A B : M8 (K:=K)} (ha : odd A) (hb : odd B) : odd (A-B) := by
  unfold odd at *
  rw [Matrix.mul_sub,Matrix.sub_mul,ha,hb,neg_sub]

theorem odd_smul (c : K) {A : M8 (K:=K)} (ha : odd A) : odd (c • A) := by
  unfold odd at *
  rw [Matrix.mul_smul,Matrix.smul_mul,ha,smul_neg]

theorem even_odd {A B : M8 (K:=K)} (ha : even A) (hb : odd B) : odd (A*B) := by
  have h := ((even_commute A).mp ha).eq
  unfold odd at *
  calc
    _ = (parityMatrix*A)*B := by noncomm_ring
    _ = A*(parityMatrix*B) := by rw [h]; noncomm_ring
    _ = _ := by rw [hb]; noncomm_ring

theorem odd_even {A B : M8 (K:=K)} (ha : odd A) (hb : even B) : odd (A*B) := by
  have h := ((even_commute B).mp hb).eq
  unfold odd at *
  calc
    _ = (parityMatrix*A)*B := by noncomm_ring
    _ = -(A*(parityMatrix*B)) := by rw [ha]; noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem odd_odd {A B : M8 (K:=K)} (ha : odd A) (hb : odd B) : even (A*B) := by
  apply (even_commute _).mpr
  unfold odd at *
  show parityMatrix*(A*B)=(A*B)*parityMatrix
  calc
    _ = (parityMatrix*A)*B := by noncomm_ring
    _ = -(A*(parityMatrix*B)) := by rw [ha]; noncomm_ring
    _ = _ := by rw [hb]; noncomm_ring

theorem odd_inv {A : M8 (K:=K)} (ha : odd A) (hd : A.det≠0) : odd (inv A) := by
  unfold odd at *
  have h := congrArg (fun M : M8 => inv A*M*inv A) ha
  have hl : inv A*(parityMatrix*A)*inv A=inv A*parityMatrix := by
    calc
      _ = inv A*parityMatrix*(A*inv A) := by noncomm_ring
      _ = _ := by rw [inv_right _ hd,mul_one]
  have hr : inv A*(-(A*parityMatrix))*inv A= -(parityMatrix*inv A) := by
    calc
      _ = -((inv A*A)*parityMatrix*inv A) := by noncomm_ring
      _ = _ := by rw [inv_left _ hd,one_mul]
  rw [hl,hr] at h
  calc
    _ = -(-(parityMatrix*inv A)) := by rw [neg_neg]
    _ = _ := by rw [← h]

theorem donor_odd (b : Base K) (h : Fin 4) (hh : 2≤h.val) : odd (D b h) := by
  apply (odd_support _).mpr
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [D,graded,hp]

theorem receiver_odd (b : Base K) (h : Fin 4) (hh : 2≤h.val) : odd (R b h) := by
  apply (odd_support _).mpr
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [R,graded,hp]

theorem L_even (s : Source K) (v : Input K)
    (hd : (D s.base.physical 1).det≠0) (hs : (S s v).det≠0) :
    even (Receiving.L s v) := by
  rw [Receiving.L,cache_eq]
  exact even_mul (even_Q s.base hd) (even_inv (even_S s v hd) hs)

theorem oddCoefficient_odd (s : Source K) (v : Input K) (p : Fin 4 → K)
    (h : Fin 2) (hd : (D s.base.physical 1).det≠0) (hs : (S s v).det≠0) :
    odd (oddCoefficient s v p h) := by
  fin_cases h
  · exact odd_add (odd_smul _ (receiver_odd _ 2 (by decide)))
      (even_odd (L_even s v hd hs)
        (odd_add (odd_smul _ (donor_odd _ 2 (by decide)))
          (odd_smul _ (donor_odd _ 3 (by decide)))))
  · exact odd_add (odd_smul _ (receiver_odd _ 3 (by decide)))
      (even_odd (L_even s v hd hs)
        (odd_sub (odd_smul _ (donor_odd _ 2 (by decide)))
          (odd_smul _ (donor_odd _ 3 (by decide)))))

theorem oddAffine_odd (s : Source K) (v : Input K) (l m c d : K)
    (h : Fin 2) (hd : (D s.base.physical 1).det≠0) (hs : (S s v).det≠0) :
    odd (affine (oddAffine s v l m h) c d) := by
  have hi : 2≤(oddIndex h).val := by fin_cases h <;> decide
  exact odd_add (odd_add (receiver_odd _ _ hi)
    (odd_smul c (oddCoefficient_odd s v _ h hd hs)))
    (odd_smul d (oddCoefficient_odd s v _ h hd hs))

theorem actual_ratio_even (s : Source K) (v : Input K) (l m c d : K)
    (hd : (D s.base.physical 1).det≠0) (hs : (S s v).det≠0)
    (hn : (affine (oddAffine s v l m 1) c d).det≠0) :
    even (affine (oddAffine s v l m 0) c d*
      inv (affine (oddAffine s v l m 1) c d)) :=
  odd_odd (oddAffine_odd s v l m c d 0 hd hs)
    (odd_inv (oddAffine_odd s v l m c d 1 hd hs) hn)

theorem refU_even (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0)
    (hl : (ActualAffineInverse.Lfull b x).det≠0) : even (refU b x) := by
  rw [refU,cache_eq,cache_eq]
  exact even_mul (even_inv (ActualAffineInverse.L_even b x) hl)
    (SourceAffineBinding.Z_even b u hd)

theorem refJ1_even (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hr : (refR b x).det≠0)
    (hl : (ActualAffineInverse.Lfull b x).det≠0) : even (refJ1 b x) := by
  rw [refJ1,cache_eq]
  exact even_mul (even_inv (SourceAffineBinding.reference_even b x) hr)
    (even_sub (even_smul _ even_one) (ActualAffineInverse.A_even b u x hd hr hl))

theorem actual_reference_even (b : GraphBase K) (u : UnitOpen b.physical)
    (l m c d : K) (hd : (D b.physical 1).det≠0)
    (hr : (refR b l).det≠0)
    (hl : (ActualAffineInverse.Lfull b l).det≠0)
    (hm : (ActualAffineInverse.Lfull b m).det≠0) :
    even (affine (evenAffine b m true) c d*
      affine (inverseAffine b l false) c d) := by
  have he : even (refR b m+d • refU b m) :=
    even_add (SourceAffineBinding.reference_even b m)
      (even_smul d (refU_even b u m hd hm))
  have hj : even (refJ0 b l+c • refJ1 b l) :=
    even_add (even_inv (SourceAffineBinding.reference_even b l) hr)
      (even_smul c (refJ1_even b u l hd hr hl))
  simpa [affine,evenAffine,inverseAffine] using even_mul he hj

end Brent.Paper2.Nonlinear.Receiving.PhysicalParityTransport
