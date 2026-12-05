import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Nonlinear.OriginalFrames
import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.MarkedGraph
import Brent.Paper2.Spectral.TargetSpanRebase

/-! The lower coordinate pencil has its own homogeneous quadratic
word relation. It must not be confused with the upper H pencil.
The four scalar components are repeated in both grades; the odd
slices multiply by the same grade-swapping permutation. -/
namespace Brent.Paper2.Spectral.LowerCanonicalTarget
open scoped BigOperators
open Nonlinear.OriginalTotal (lowerRow lower)
variable {K : Type*} [Field K] [CharZero K]
abbrev M := Matrix (Fin 8) (Fin 8) K

def pattern (odd : Bool) (v : Fin 4 → K) : M :=
  fun i j => if j.val=(i.val+if odd then 4 else 0)%8 then
    v (Fin.ofNat 4 i.val) else 0

theorem pattern_mul (p q : Bool) (v w : Fin 4 → K) :
    pattern p v*pattern q w=pattern (Bool.xor p q) (fun i => v i*w i) := by
  ext i j
  cases p <;> cases q <;> fin_cases i <;> fin_cases j <;>
    simp [pattern,Matrix.mul_apply,Fin.sum_univ_succ,Fin.ofNat,Bool.xor]

theorem pattern_one : pattern false (fun _ : Fin 4 => (1 : K))=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pattern,Matrix.one_apply]

theorem pattern_commute (p q : Bool) (v w : Fin 4 → K) :
    Commute (pattern p v) (pattern q w) := by
  show pattern p v*pattern q w=pattern q w*pattern p v
  rw [pattern_mul,pattern_mul]
  cases p <;> cases q <;> simp [Bool.xor,mul_comm]

theorem lower_pattern (A T c : K) (h : Fin 4) :
    lower A T c h=pattern (decide (h.val≥2)) (lowerRow A T c h) := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [lower,pattern,Fin.ofNat]

def reference (A T c : K) (i : Fin 4) : K :=
  lowerRow A T c 0 i+lowerRow A T c 1 i

def value (A T c : K) (h : Fin 3) (i : Fin 4) : K :=
  lowerRow A T c h.succ i/reference A T c i

def normalized (A T c : K) (h : Fin 3) : M :=
  pattern (decide (h.val≥1)) (value A T c h)

theorem normalized_commute (A T c : K) (i j : Fin 3) :
    Commute (normalized A T c i) (normalized A T c j) :=
  pattern_commute _ _ _ _

theorem reference_inverse (A T c : K)
    (hu : ∀ i : Fin 4, reference A T c i≠0) :
    (lower A T c 0+lower A T c 1)*
      pattern false (fun i => (reference A T c i)⁻¹)=1 := by
  have h : lower A T c 0+lower A T c 1=
      pattern false (reference A T c) := by
    ext i j
    rw [lower_pattern,lower_pattern]
    simp [pattern,reference,Matrix.add_apply,← ite_add]
  rw [h,pattern_mul,show Bool.xor false false=false by decide]
  simpa [hu] using (pattern_one (K:=K))

theorem normalized_binding (A T c : K) (h : Fin 3) :
    lower A T c h.succ*pattern false (fun i => (reference A T c i)⁻¹)=
      normalized A T c h := by
  rw [lower_pattern,pattern_mul]
  fin_cases h <;> rfl

def den (A T : K) : K :=
  3*A^2*T-A^2-A*T^3+5*A*T+T^4+T^3

/-- Columns are bc,b²,a² and rows are I,a,c².
These formulas follow from the four scalar entries of the actual
lower pencil; the fourth component is checked as an identity. -/
def relation (A T : K) : Matrix (Fin 3) (Fin 3) K :=
  let d := den A T
  let k := A+T^2
  !![0,1,0;
    (A+T)*k*(T-1)/d,
    -2*(T-1)*(A^3-A^2*T^2-A^2*T+A^2+A*T^3-3*A*T^2-3*A*T-2*T^4-T^3)/((A+1)*d),
    4*A*T*(A+1)/d;
    -(A+T)*k*(T-1)/d,
    -k*(A^2*T+A^2-A*T^2+4*A*T+A+4*T^3-T^2-T)/((A+1)*d),
    -(A-T)*k*(T+1)/d]

def base (A T c : K) (i : Fin 3) (j : Fin 4) : K :=
  ![1,value A T c 0 j,(value A T c 2 j)^2] i

def extra (A T c : K) (i : Fin 3) (j : Fin 4) : K :=
  ![value A T c 1 j*value A T c 2 j,
    (value A T c 1 j)^2,(value A T c 0 j)^2] i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem scalar_words (A T c : K)
    (hA : A+1≠0) (hk : A+T^2≠0) (hc : c≠0)
    (hd : den A T≠0)
    (hu : ∀ i : Fin 4, reference A T c i≠0)
    (i : Fin 3) (j : Fin 4) :
    extra A T c i j=∑ l : Fin 3, relation A T l i*base A T c l j := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  fin_cases i <;> fin_cases j <;>
    simp [extra,base,value,relation,reference,lowerRow,Fin.sum_univ_succ] <;>
    field_simp [hA,hk,hc,hd] at h0 h1 h2 h3 ⊢ <;>
    simp [den] at h0 h1 h2 h3 ⊢ <;> ring

/-- The full matrix word identities, not just scalar evaluations
at a marked value. -/
theorem matrix_words (A T c : K)
    (hA : A+1≠0) (hk : A+T^2≠0) (hc : c≠0)
    (hd : den A T≠0) (hu : ∀ i : Fin 4, reference A T c i≠0)
    (i : Fin 3) :
    (![normalized A T c 1*normalized A T c 2,
       normalized A T c 1*normalized A T c 1,
       normalized A T c 0*normalized A T c 0] : Fin 3 → M) i=
      ∑ l : Fin 3, relation A T l i •
        (![1,normalized A T c 0,normalized A T c 2*normalized A T c 2] :
          Fin 3 → M) l := by
  ext x y
  fin_cases i <;>
    simp only [normalized,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const,pattern_mul,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    rw [← pattern_one (K:=K)] <;>
    simp [pattern] <;>
    split <;> simp_all [← pow_two] <;>
    first
    | exact scalar_words A T c hA hk hc hd hu 0 (Fin.ofNat 4 x.val)
    | exact scalar_words A T c hA hk hc hd hu 1 (Fin.ofNat 4 x.val)
    | exact scalar_words A T c hA hk hc hd hu 2 (Fin.ofNat 4 x.val)

end Brent.Paper2.Spectral.LowerCanonicalTarget
