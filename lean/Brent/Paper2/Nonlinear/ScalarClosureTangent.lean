import Brent.Paper2.Nonlinear.ScalarTangentClosure
import Brent.Paper2.Nonlinear.OddFunctionalKernel

/-! Compatibility facade for the original tangent-rank interface.
The historical full null-vector pairing remains available here; the
actual closure path uses the supplied inverse-column certificate. -/
namespace Brent.Paper2.Nonlinear.ScalarClosure
open scoped BigOperators
open MvPolynomial OddRankPolynomial
open OddRankSource
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Independently replayed pairing: 257 - 906*586 = 153 mod 1013.
The Lean check uses the actual weight and the actual normalized
null vector, not the documentary residue. -/
theorem tangent_pairing :
    (∑ j : Fin 448, weight OddRankWitness.witness j *
      OddFunctional.nullVector j) = (153 : OddRuling.F) := by decide +kernel

end
end Brent.Paper2.Nonlinear.ScalarClosure
