import Brent.Paper2.Nonlinear.PhysicalReference
import Brent.Paper2.Nonlinear.NormalizedPairing
import Brent.Paper2.Nonlinear.RootFreeEven

/-! Direct full-field source resolvent. The alternating pairing
eliminates the entire inverse of the reference pencil at a graph
root. In particular the matrix donor numerator is linear in the
root, before the two-root coefficient reduction. -/
namespace Brent.Paper2.Nonlinear.PhysicalReference
open PhysicalSource Receiving
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem omega_skew (b : PhysicalSource.Base K) :
    (Om b).transpose = -Om b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Om,graded,omega,Matrix.transpose_apply,Matrix.neg_apply,Fin.ofNat] <;> ring

theorem transpose_pairing (b : PhysicalSource.Base K) (u : UnitOpen b) :
    (R b 0).transpose * Om b * D b 1 =
      (R b 1).transpose * Om b * D b 0 := by
  have h := congrArg Matrix.transpose (full_pairing b u 0)
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,omega_skew,
    Matrix.mul_neg,Matrix.neg_mul,neg_inj] at h
  simpa [mul_assoc] using h.symm

theorem reference_linear (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (x : K) :
    (refR b x).transpose * Om b.physical =
      ((R b.physical 1).transpose * Om b.physical) * shift (X b) x := by
  let O := Om b.physical
  let A := (R b.physical 1).transpose * O
  have h := congrArg (fun M : M8 => M * inv (D b.physical 1))
    (transpose_pairing b.physical u)
  simp only [mul_assoc,inv_right _ hd,mul_one] at h
  have h0 : (R b.physical 0).transpose * O = A * X b := by
    simpa only [A,O,X,cache_eq,mul_assoc] using h
  rw [refR,cache_eq,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.add_mul,Matrix.smul_mul,h0,shift,Matrix.mul_add,
    Matrix.mul_smul,mul_one]
  rfl

/-- Exact polynomial division in the actual donor algebra. No
assumption on the value of any modular commutator is involved. -/
theorem matrix_division (b : GraphBase K) (x : K) :
    shift (X b) x *
      (X b - (cg b.physical+x) • (1 : M8)) =
      Q b - (x*x+cg b.physical*x-b.A) • (1 : M8) := by
  simp only [shift,Q,cache_eq,Matrix.add_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
    smul_smul,add_smul,sub_smul]
  module

theorem root_resolvent (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (x : K)
    (hx : x*x+cg b.physical*x-b.A=0)
    (href : ((refR b x).transpose * Om b.physical).det ≠ 0) :
    refU b x =
      (X b - (cg b.physical+x) • (1 : M8))*D b.physical 1 := by
  let A := (refR b x).transpose * Om b.physical
  let N := (X b - (cg b.physical+x) • (1 : M8))*D b.physical 1
  have h : A*N=weightedZ b := by
    unfold A N
    rw [reference_linear b u hd x, mul_assoc, ← mul_assoc (shift (X b) x),
      matrix_division b x,hx,zero_smul,sub_zero]
    simp only [weightedZ,cache_eq]
    noncomm_ring
  unfold refU
  rw [cache_eq,cache_eq]
  change inv A * weightedZ b=N
  rw [← h,← mul_assoc,inv_left A href,one_mul]

/-- The same identity with the inverse-free pencil rewritten
directly in the original donor slices. -/
theorem root_resolvent_linear (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (x : K)
    (hx : x*x+cg b.physical*x-b.A=0)
    (href : ((refR b x).transpose * Om b.physical).det ≠ 0) :
    refU b x = D b.physical 0-(cg b.physical+x) • D b.physical 1 := by
  rw [root_resolvent b u hd x hx href,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,donor_zero b hd]

/-- Exact specialization of Q(X)/(X+x) to the original graph root.
This is the root-free resolvent used by the even receiving map. -/
theorem root_resolvent_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (x : K)
    (hx : x*x+cg b.physical*x-b.A=0)
    (href : ((refR b x).transpose * Om b.physical).det ≠ 0)
    (hs : (shift (X b) x).det ≠ 0) :
    resolvent b x=refU b x := by
  have h : Q b = (X b-(cg b.physical+x) • (1 : M8))*shift (X b) x := by
    have h' := matrix_division b x
    rw [hx,zero_smul,sub_zero] at h'
    calc
      _ = shift (X b) x * (X b-(cg b.physical+x) • (1 : M8)) := h'.symm
      _ = _ := by
        simp only [shift,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,
          Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,smul_smul]
        module
  rw [resolvent,h,mul_assoc,inv_right _ hs,mul_one,
    root_resolvent b u hd x hx href]

end Brent.Paper2.Nonlinear.PhysicalReference
