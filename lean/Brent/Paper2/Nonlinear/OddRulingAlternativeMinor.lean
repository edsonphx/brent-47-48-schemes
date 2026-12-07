import Brent.Paper2.Nonlinear.OddRulingOperator

/-! The alternative odd minor of `OddRankAlternative`: the first 447 rows of
`OddRuling.minor` and the first unit coordinate as the last row. It is stated
here, with the same definition, so that its certificate does not depend on
the polynomial source modules. `OddRankAlternative.minor` is this matrix by
`rfl`. -/

namespace Brent.Paper2.Nonlinear.OddRuling
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

def alternativeMinor : M 448 :=
  cache (fun i j =>
    if i.val < 447 then minor i j
    else if j=0 then 1 else 0)

end Brent.Paper2.Nonlinear.OddRuling
