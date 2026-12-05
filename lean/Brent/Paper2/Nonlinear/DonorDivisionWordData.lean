import Brent.Paper2.Nonlinear.SourceAlternatingCore
import Brent.Paper2.Nonlinear.DonorResolventWordData

/-! Three reduced polynomial words for the weighted donor division.
The quotient formulas are checked against the actual source in
independent entries. They are not rational inverses or sample fits. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionWords
open PhysicalSource SourceAlternating
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def srUnit (p : Base K) : K := (p.s+p.r)*(p.s*p.r+1)
def tinyAdj (p : Base K) : M4 (K:=K) :=
  PfaffianAdjugate.adj (entries (tiny p))

theorem tiny_entries (p : Base K) :
    SkewProduct.skew (entries (tiny p))=tiny p := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem tiny_inverse_numerator (p : Base K) :
    tinyAdj p*tiny p=pf (tiny p) • (1 : M4) := by
  have h := PfaffianAdjugate.right (entries (tiny p))
  simpa only [tiny_entries,tinyAdj,pf] using h

theorem tiny_inverse_numerator_right (p : Base K) :
    tiny p*tinyAdj p=pf (tiny p) • (1 : M4) := by
  have h := PfaffianAdjugate.left (entries (tiny p))
  simpa only [tiny_entries,tinyAdj,pf] using h

theorem tiny_pf_factor (p : Base K) :
    pf (tiny p)=4*p.A*p.T*p.r*srUnit p := by
  simp [pf,entries,tiny,SkewProduct.skew,SkewProduct.pf,srUnit,k] <;> ring


end Brent.Paper2.Nonlinear.Receiving.DonorDivisionWords
