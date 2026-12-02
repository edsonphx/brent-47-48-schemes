import Brent.Paper2.Nonlinear.PhysicalReferenceMap
import Brent.Paper2.Nonlinear.PhysicalPairingAssembly
import Brent.Paper2.Nonlinear.Pairing0
import Brent.Paper2.Nonlinear.RootFreeResolvent
import Mathlib.Tactic.Module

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
  have hp := full_pairing_of_blocks b 0 (pairing0 b u) (pairing0 (flip b) u.flip)
  ext i j
  have h := congrArg (fun M : M8 => M i j) (congrArg Matrix.transpose hp).symm
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,omega_skew,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply,neg_inj,mul_assoc] using h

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

/-- Exact polynomial division in the actual donor algebra. No
assumption on the value of any modular commutator is involved. -/
theorem matrix_division (b : GraphBase K) (x : K) :
    shift (X b) x *
      (X b - (cg b.physical+x) • (1 : M8)) =
      Q b - (x*x+cg b.physical*x-b.A) • (1 : M8) := by
  have hs : X b - (cg b.physical+x) • (1 : M8) =
      shift (X b) (-(cg b.physical+x)) := by
    simp only [shift,neg_smul,sub_eq_add_neg]
  rw [hs,shift_product]
  have hc : x + -(cg b.physical+x) = -cg b.physical := by ring
  have hx : x * -(cg b.physical+x) = -(x*x+cg b.physical*x) := by ring
  rw [hc,hx]
  simp only [Q,cache_eq,neg_smul,sub_smul]
  abel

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
    simp only [mul_assoc]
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
  rw [resolvent_at_donor_root b x hx hd hs,
    root_resolvent_linear b u hd x hx href]

/-- The alternating pairing binds the actual resolvent throughout
the regular domain, not just at the two unperturbed graph roots. -/
theorem resolvent_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (x : K)
    (href : ((refR b x).transpose * Om b.physical).det ≠ 0)
    (hs : (shift (X b) x).det ≠ 0) :
    resolvent b x=refU b x := by
  let A := (refR b x).transpose * Om b.physical
  have hc : shift (X b) x*Q b=Q b*shift (X b) x := by
    simp only [shift,Q,cache_eq,Matrix.add_mul,Matrix.mul_add,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,smul_smul,mul_assoc]
    module
  have he : A*resolvent b x=weightedZ b := by
    unfold A
    rw [reference_linear b u hd x]
    unfold Receiving.resolvent
    calc
      _ = ((R b.physical 1).transpose*Om b.physical)*
        (shift (X b) x*Q b)*inv (shift (X b) x)*D b.physical 1 := by simp only [mul_assoc]
      _ = ((R b.physical 1).transpose*Om b.physical)*
        Q b*(shift (X b) x*inv (shift (X b) x))*D b.physical 1 := by
          rw [hc]
          simp only [mul_assoc]
      _ = _ := by rw [inv_right _ hs,mul_one,weightedZ,cache_eq]
  unfold refU
  rw [cache_eq,cache_eq]
  change resolvent b x=inv A*weightedZ b
  rw [← he,← mul_assoc,inv_left A href,one_mul]

/-- The two actual even pencils, in the root coordinates used by
the cross-commutator certificate. -/
theorem receiving_pencils (s : Source K) (v : Input K) (l m : K)
    (u : UnitOpen s.base.physical) (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hd : (D s.base.physical 1).det≠0)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0)
    (hRl : ((refR s.base l).transpose*Om s.base.physical).det≠0)
    (hRm : ((refR s.base m).transpose*Om s.base.physical).det≠0) :
    receiving s v 0+l • receiving s v 1=
      refR s.base l+(v.a+v.b*l) • refU s.base l ∧
    receiving s v 0+m • receiving s v 1=
      refR s.base m+(v.a+v.b*m) • refU s.base m := by
  rw [receiving_zero_roots s v l m hne hs hp hd hl hm,
    receiving_one_roots s v l m hne hs hp hd hl hm,
    resolvent_binding s.base u hd l hRl hl,
    resolvent_binding s.base u hd m hRm hm]
  constructor <;> ext i j <;>
    simp [refR,cache_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Receiving.leftWeight,Receiving.rightWeight] <;>
    field_simp [sub_ne_zero.mpr hne] <;> ring

end Brent.Paper2.Nonlinear.PhysicalReference
