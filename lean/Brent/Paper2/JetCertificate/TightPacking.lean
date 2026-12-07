import Init.Data.Int.Bitwise.Lemmas
import Brent.Paper2.JetCertificate.PackedTensor

/-! Degree-specific exact signed packing. The checker verifies the
bounds on the same evaluated rows that are contracted. The envelope is
a sum over the actual ordered degree triples, not a heuristic or modular
assumption. Existing 160-bit packing remains a public specification. -/
namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators

def tightRadix : Int := 2^60

/-- Conservative integral bounds at a sum-six simplex node. These
numbers are checked on the actual values, not assumed from the archive. -/
def tightBound (d : Degree) : Int :=
  ![8, 1536, 19008, 1885248, 137759616, 25586648064, 2779479318528] d

def TightNodeBound (v : Degree → V → Int) : Prop :=
  ∀ d x, |v d x| ≤ tightBound d

theorem tightBound_nonneg (d : Degree) : 0 ≤ tightBound d := by
  fin_cases d <;> decide +kernel

theorem tightBound_le_original (d : Degree) : tightBound d ≤ valueBound := by
  fin_cases d <;> decide +kernel

theorem TightNodeBound.toOriginal {v : Degree → V → Int}
    (h : TightNodeBound v) : NodeBound v :=
  fun d x => (h d x).trans (tightBound_le_original d)

def tripleBound (p : Powers) : Int :=
  tightBound p.1 * tightBound p.2.1 * tightBound p.2.2

theorem tripleBound_nonneg (p : Powers) : 0 ≤ tripleBound p := by
  exact mul_nonneg (mul_nonneg (tightBound_nonneg _) (tightBound_nonneg _))
    (tightBound_nonneg _)

theorem nodeTerm_tight_bound (v : Degree → V → Int) (hv : TightNodeBound v)
    (p : Powers) (s : Term48) (e : E) :
    |nodeTerm v p s e| ≤ tripleBound p := by
  rw [nodeTerm, abs_mul, abs_mul]
  exact mul_le_mul
    (mul_le_mul (hv _ _) (hv _ _) (abs_nonneg _) (tightBound_nonneg _))
    (hv _ _) (abs_nonneg _)
    (mul_nonneg (tightBound_nonneg _) (tightBound_nonneg _))

def degreeEnvelope (d : Degree) : Int :=
  48 * ∑ p : Powers, if weight p = d.val then tripleBound p else 0

/-- Only seven small arithmetic decisions. Every ordered triple is
included, including all repeated degrees. -/
theorem degreeEnvelope_lt (d : Degree) : degreeEnvelope d < tightRadix := by
  fin_cases d <;> decide +kernel

theorem tensorValue_tight_bound (v : Degree → V → Int)
    (hv : TightNodeBound v) (d : Degree) (e : E) :
    |tensorValue v d.val e| < tightRadix := by
  apply lt_of_le_of_lt _ (degreeEnvelope_lt d)
  unfold tensorValue
  calc
    |∑ s : Term48, ∑ p : Powers,
        if weight p = d.val then nodeTerm v p s e else 0| ≤
      ∑ s : Term48, |∑ p : Powers,
        if weight p = d.val then nodeTerm v p s e else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Term48, ∑ p : Powers,
        if weight p = d.val then tripleBound p else 0 := by
      apply Finset.sum_le_sum
      intro s _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : weight p = d.val
      · simp only [hp, if_true]
        exact nodeTerm_tight_bound v hv p s e
      · simp [hp]
    _ = degreeEnvelope d := by
      simp [degreeEnvelope, Term48, nsmul_eq_mul]

def tightPackFactor (v : Degree → V → Int) (d : Degree)
    (s : Term48) (m : Mode) : Int :=
  signedPack (match m with
    | .u => tightRadix^256
    | .v => tightRadix^16
    | .w => tightRadix) 16 (fun a => v d (s,m,axisEntry a))

/-- For a power-of-two radix, Horner packing needs only an exact signed
integer shift, not multiplication by a wide integer. Negative digits
retain their exact mathematical values. -/
def signedPackShift (width : Nat) : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + (signedPackShift width n (fun i => f i.succ) <<< width)

theorem signedPackShift_eq (width n : Nat) (f : Fin n → Int) :
    signedPackShift width n f = signedPack ((2 : Int)^width) n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [signedPackShift, signedPack, ih, Int.shiftLeft_eq]
    ring

/-- The executable node checker uses shifts of 15360, 960 and 60 bits.
The signed-radix specification and its coefficient bound are unchanged. -/
def tightPackedFactorRows (v : Degree → V → Int) :
    Array (Array (Int × Int × Int)) :=
  Array.ofFn (fun d : Degree => Array.ofFn (fun s : Term48 =>
    (signedPackShift (60*256) 16 (fun a => v d (s,.u,axisEntry a)),
      signedPackShift (60*16) 16 (fun a => v d (s,.v,axisEntry a)),
      signedPackShift 60 16 (fun a => v d (s,.w,axisEntry a)))))

theorem tightPackedFactorAt_eq (v : Degree → V → Int) :
    packedFactorAt (tightPackedFactorRows v) = tightPackFactor v := by
  have hu : (2 : Int)^(60*256 : Nat) = tightRadix^256 := by
    rw [pow_mul, tightRadix]
  have hv : (2 : Int)^(60*16 : Nat) = tightRadix^16 := by
    rw [pow_mul, tightRadix]
  have hw : (2 : Int)^60 = tightRadix := rfl
  funext d s m
  cases m <;> simp only [packedFactorAt, tightPackedFactorRows, tightPackFactor,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos d.isLt, dif_pos s.isLt, Option.getD_some, signedPackShift_eq, hu,hv,hw]

/-- Same actual tensor, merely a narrower radix in the exact packing. -/
theorem tightPackedTensor_eq (v : Degree → V → Int) (d : Nat) :
    packCube tightRadix (fun a b c =>
      tensorValue v d (axisEntry a,axisEntry b,axisEntry c)) =
    packedTensorWithFactors (tightPackFactor v) d := by
  simp only [tensorValue, packCube_sum, packedTensorWithFactors_eq_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : weight p = d
  · simp only [h, if_true, nodeTerm, packCube_product, tightPackFactor]
  · simp [h, packCube, signedPack_zero_fun]

theorem tightTensorValue_zero (v : Degree → V → Int) (d : Degree)
    (hv : TightNodeBound v)
    (hz : packedTensorWithFactors (tightPackFactor v) d.val = 0)
    (e : E) : tensorValue v d.val e = 0 := by
  have hp := packCube_zero tightRadix (by norm_num [tightRadix])
    (fun a b c => tensorValue v d.val (axisEntry a,axisEntry b,axisEntry c))
    (fun a b c => tensorValue_tight_bound v hv d _)
    ((tightPackedTensor_eq v d.val).trans hz)
  obtain ⟨a,b,c⟩ := e
  simpa only [Equiv.apply_symm_apply] using
    hp (axisEntry.symm a) (axisEntry.symm b) (axisEntry.symm c)

/-- Preserve the original public packed-zero interface without computing
its large integer. This is a symbolic consequence of all digit zeros. -/
theorem tightPacked_implies_original (v : Degree → V → Int) (d : Degree)
    (hv : TightNodeBound v)
    (hz : packedTensorWithFactors (tightPackFactor v) d.val = 0) :
    packedTensor v d.val = 0 := by
  rw [← packedTensor_eq]
  have h : ∀ a b c : Axis,
      tensorValue v d.val (axisEntry a,axisEntry b,axisEntry c) = 0 :=
    fun a b c => tightTensorValue_zero v d hv hz _
  simp only [h, packCube, signedPack_zero_fun]

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.degreeEnvelope_lt
#print axioms Brent.Paper2.JetCertificate.tensorValue_tight_bound
#print axioms Brent.Paper2.JetCertificate.tightPacked_implies_original
