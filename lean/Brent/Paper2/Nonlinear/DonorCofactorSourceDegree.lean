import Brent.Paper2.Nonlinear.DonorCofactorFrame
import Brent.Paper2.Nonlinear.QuinticCofactorPencil
import Brent.Paper2.Nonlinear.PairingOpen

/-! The original reduced donor matrices are affine in either source
coordinate while the other five physical coordinates remain fixed.
The original parity destination is included in each affine identity.
Consequently thirty-six exact graph-polynomial samples suffice for each
complete donor cofactor word. -/
namespace Brent.Paper2.Nonlinear.DonorCofactorSourceDegree
open PhysicalSource DonorPolynomial DonorSourceFrame DonorCofactorFrame
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false

def sourceAt (b : Base K) (s r : K) : Base K := {b with s:=s,r:=r}

@[simp] theorem sourceAt_self (b : Base K) : sourceAt b b.s b.r=b := by
  cases b
  rfl

@[simp] theorem scale_at (b : Base K) (s r : K) :
    sourceScale (sourceAt b s r)=sourceScale b := rfl
@[simp] theorem weights_at (b : Base K) (s r : K) :
    rowWeight (sourceAt b s r)=rowWeight b := rfl
@[simp] theorem directions_at (b : Base K) (s r : K) (h : Fin 4) :
    directions (sourceAt b s r) h=directions b h := rfl
@[simp] theorem shift_at (b : Base K) (s r : K) (h : Fin 4) :
    shift (sourceAt b s r) h=shift b h := rfl

theorem next_at (b : Base K) (s r : K) (h : Fin 4) :
    next (sourceAt b s r) h=sourceAt b (parity h*s) (parity h*r) := by
  by_cases hh : h.val<2 <;> simp [next,parity,hh,sourceAt,PhysicalSource.flip]

theorem reduced_first_affine (b : Base K) (h : Fin 4) (s0 s1 r x : K) :
    reduced (sourceAt b (s0+x*s1) r) h=
      reduced (sourceAt b s0 r) h+
        x • (reduced (sourceAt b (s0+s1) r) h-reduced (sourceAt b s0 r) h) := by
  by_cases hh : h.val<2
  all_goals
    ext i j
    simp only [reduced,scale_at,weights_at,directions_at,shift_at,next_at]
    fin_cases i <;> fin_cases j <;>
      simp [left,cofactor,EvenPencilFrame.leftFrame,EvenPencilFrame.rightCofactor,
        evenPencilFrame,sourceAt,k,parity,hh,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply] <;>
      ring

theorem reduced_second_affine (b : Base K) (h : Fin 4) (s r0 r1 x : K) :
    reduced (sourceAt b s (r0+x*r1)) h=
      reduced (sourceAt b s r0) h+
        x • (reduced (sourceAt b s (r0+r1)) h-reduced (sourceAt b s r0) h) := by
  by_cases hh : h.val<2
  all_goals
    ext i j
    simp only [reduced,scale_at,weights_at,directions_at,shift_at,next_at]
    fin_cases i <;> fin_cases j <;>
      simp [left,cofactor,EvenPencilFrame.leftFrame,EvenPencilFrame.rightCofactor,
        evenPencilFrame,sourceAt,k,parity,hh,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply] <;>
      ring

def factors (b : Base K) (h k : Fin 4) (s r : K) : Fin 6 → M4 (K:=K) :=
  ![reduced (sourceAt b s r) h,
    reduced (next (sourceAt b s r) h) 1,
    reduced (next (sourceAt b s r) h) k,
    reduced (sourceAt b s r) k,
    reduced (next (sourceAt b s r) k) 1,
    reduced (next (sourceAt b s r) k) h]

def defect (b : Base K) (h k : Fin 4) (s r : K) : M4 (K:=K) :=
  reducedWord (sourceAt b s r) h k-reducedWord (sourceAt b s r) k h

theorem factors_first_affine (b : Base K) (h k : Fin 4) (r x : K) (i : Fin 6) :
    factors b h k x r i=factors b h k 0 r i+
      x • (factors b h k 1 r i-factors b h k 0 r i) := by
  fin_cases i
  · simpa [factors] using reduced_first_affine b h 0 1 r x
  · simpa [factors,next_at,mul_comm] using
      reduced_first_affine b 1 0 (parity h) (parity h*r) x
  · simpa [factors,next_at,mul_comm] using
      reduced_first_affine b k 0 (parity h) (parity h*r) x
  · simpa [factors] using reduced_first_affine b k 0 1 r x
  · simpa [factors,next_at,mul_comm] using
      reduced_first_affine b 1 0 (parity k) (parity k*r) x
  · simpa [factors,next_at,mul_comm] using
      reduced_first_affine b h 0 (parity k) (parity k*r) x

theorem factors_second_affine (b : Base K) (h k : Fin 4) (s x : K) (i : Fin 6) :
    factors b h k s x i=factors b h k s 0 i+
      x • (factors b h k s 1 i-factors b h k s 0 i) := by
  fin_cases i
  · simpa [factors] using reduced_second_affine b h s 0 1 x
  · simpa [factors,next_at,mul_comm] using
      reduced_second_affine b 1 (parity h*s) 0 (parity h) x
  · simpa [factors,next_at,mul_comm] using
      reduced_second_affine b k (parity h*s) 0 (parity h) x
  · simpa [factors] using reduced_second_affine b k s 0 1 x
  · simpa [factors,next_at,mul_comm] using
      reduced_second_affine b 1 (parity k*s) 0 (parity k) x
  · simpa [factors,next_at,mul_comm] using
      reduced_second_affine b h (parity k*s) 0 (parity k) x

theorem value_first (b : Base K) (h k : Fin 4) (r x : K) :
    QuinticCofactorPencil.value (factors b h k 0 r)
      (fun i => factors b h k 1 r i-factors b h k 0 r i) x=
        defect b h k x r := by
  unfold QuinticCofactorPencil.value
  simp only [← factors_first_affine]
  rfl

theorem value_second (b : Base K) (h k : Fin 4) (s x : K) :
    QuinticCofactorPencil.value (factors b h k s 0)
      (fun i => factors b h k s 1 i-factors b h k s 0 i) x=
        defect b h k s x := by
  unfold QuinticCofactorPencil.value
  simp only [← factors_second_affine]
  rfl

theorem zero_first_of_samples (b : Base K) (h k : Fin 4) (r : K)
    (hc : ∀ q : Fin 6,defect b h k (QuinticCoefficientSampling.nodes q) r=0)
    (s : K) : defect b h k s r=0 := by
  rw [← value_first]
  apply QuinticCofactorPencil.zero_of_samples
  intro q
  rw [value_first]
  exact hc q

theorem zero_second_of_samples (b : Base K) (h k : Fin 4) (s : K)
    (hc : ∀ q : Fin 6,defect b h k s (QuinticCoefficientSampling.nodes q)=0)
    (r : K) : defect b h k s r=0 := by
  rw [← value_second]
  apply QuinticCofactorPencil.zero_of_samples
  intro q
  rw [value_second]
  exact hc q

/-- No graph coordinate is sampled. The thirty-six hypotheses are
polynomial identities in all four unchanged graph coordinates. -/
theorem zero_of_grid (b : Base K) (h k : Fin 4)
    (hc : ∀ i j : Fin 6,defect b h k
      (QuinticCoefficientSampling.nodes i) (QuinticCoefficientSampling.nodes j)=0)
    (s r : K) : defect b h k s r=0 := by
  apply zero_first_of_samples
  intro i
  exact zero_second_of_samples b h k _ (hc i) r

theorem reduced_word_eq_of_grid (b : Base K) (h k : Fin 4)
    (hc : ∀ i j : Fin 6,defect b h k
      (QuinticCoefficientSampling.nodes i) (QuinticCoefficientSampling.nodes j)=0) :
    reducedWord b h k=reducedWord b k h := by
  have hz := zero_of_grid b h k hc b.s b.r
  rw [defect,sourceAt_self] at hz
  exact sub_eq_zero.mp hz

/-- Transfer into the original donor word uses only A,T exclusions
already contained in the original physical source open. -/
theorem word_eq_of_grid (b : Base K) (u : UnitOpen b) (h k : Fin 4)
    (hc : ∀ i j : Fin 6,defect b h k
      (QuinticCoefficientSampling.nodes i) (QuinticCoefficientSampling.nodes j)=0) :
    DonorPolynomial.word b h k=DonorPolynomial.word b k h := by
  apply DonorCofactorFrame.word_eq_of_reduced b h k
  · exact mul_ne_zero (mul_ne_zero (by norm_num) u.A) u.T
  · exact reduced_word_eq_of_grid b h k hc

end Brent.Paper2.Nonlinear.DonorCofactorSourceDegree
