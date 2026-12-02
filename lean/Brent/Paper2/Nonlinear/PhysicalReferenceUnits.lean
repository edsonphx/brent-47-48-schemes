import Brent.Paper2.Nonlinear.SourceResolvent
import Brent.Paper2.Nonlinear.PhysicalFormRegularity

/-! The weighted physical reference already contains the receiver
and alternating-form unit conditions used by cross commutation. -/
namespace Brent.Paper2.Nonlinear.PhysicalReference

open PhysicalSource Receiving
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original reference factorization forces the fixed receiver
slice to be regular whenever one weighted reference is regular. -/
theorem receiver_one_nonzero_of_reference (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (x : K)
    (href : ((refR b x).transpose * Om b.physical).det ≠ 0) :
    (R b.physical 1).det ≠ 0 := by
  intro hr
  apply href
  rw [reference_linear b u hd x]
  simp only [Matrix.det_mul,Matrix.det_transpose,hr,zero_mul]

/-- The source coordinate `r` needs no separate nonvanishing premise
on the regular weighted-reference chart. -/
theorem r_nonzero_of_reference (b : GraphBase K) (x : K)
    (href : ((refR b x).transpose * Om b.physical).det ≠ 0) : b.r ≠ 0 :=
  r_nonzero_of_omega b.physical (omega_nonzero_of_gram b x href)

end Brent.Paper2.Nonlinear.PhysicalReference
