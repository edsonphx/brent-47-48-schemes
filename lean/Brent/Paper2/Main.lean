import Brent.Paper2.Core
import Brent.Paper2.RationalUpper
import Brent.Paper2.Integral
import Brent.Paper2.Orbit

/-!
# Paper 2 — composition targets

WRITING BRANCH: no compilation has been performed.

The concrete binary proof scripts are in Orbit and BinaryLift. The
characteristic-zero upper bound is in RationalUpper. The abstract
all-orders lower-bound composition below deliberately exposes its
mathematical hypotheses. It is NOT the unconditional DPS48 theorem.

Outstanding obligations for the actual Paper 2 source:
* import and bind the five-base CoreData and all ambient chart maps;
* instantiate the exact polynomial certificates for the cubic, donor
  division, resolvents, trace selector, cross and odd remainders;
* prove the regular 18-dimensional invariant-graph chart and faithful
  descent, then use Closure with the actual 84-column unit minor;
* identify the divisor image with B, specialize the boundary to the
  marked chart, and prove the strict prime inclusion after localization;
* prove ordered etale root/projector recovery at the marked point,
  and ambient formal equivalence including sixth-line transport;
* transfer dimension through completion; derive the integral
  completion and special-fiber theorem, and finish binary ramified
  obstruction and the secondary results of the manuscript.

No receipt, successful external program, or presumed rank upper bound
is a Lean axiom. The final unconditional theorem must remove every
hypothesis below using the actual archived coefficients.
-/
namespace Brent.Paper2

/-- Final dimension arithmetic after the actual normalized core transfer.
The supplied map must carry the actual 48-term local ring, not a surrogate
ring with a chosen dimension. -/
theorem dps48_dimension_of_core_transfer
    (d : Core.CoreData) (hs)
    (P : PrimeSpectrum (Core.LocalRing d hs))
    (c : LTSeries (PrimeSpectrum (Core.LocalRing d hs)))
    (hP : P < c.head) (hlen : c.length = 8)
    (hupper : ringKrullDim (Core.LocalRing d hs) ≤ 9)
    (hambient : ringKrullDim DPS48LocalRing =
      ringKrullDim (Core.LocalRing d hs) + 142) :
    ringKrullDim DPS48LocalRing = 151 := by
  rw [hambient,Core.dimension_nine d hs P c hP hlen hupper]
  norm_num

/-- Exact tangent rank follows once the local-dimension lower bound
has been established. The opposite inequality is already modular. -/
theorem dps48_rank_of_dimension (h : 151 ≤ ringKrullDim DPS48LocalRing) :
    Module.finrank Rat (Submodule.span Rat (Set.range
      (fun x : V48 => fun e : E48 => (dps48 Rat).jacobianColumn
        x e.1 e.2.1 e.2.2))) = 2153 := by
  have hu := h.trans (pointLocalDimension_le (dps48 Rat) dps48_rat_solves)
  rw [variable_count_48] at hu
  have hl := dps48_jacobian_rank_rat_ge
  norm_cast at hu
  omega

end Brent.Paper2
