import Brent.Paper2.Orbit.Checks.AT47
import Brent.Paper2.Orbit.Checks.KM47
import Brent.Paper2.Orbit.Checks.C3
import Brent.Paper2.Orbit.Checks.C4
import Brent.Paper2.Orbit.Checks.C5
import Brent.Paper2.Orbit.Checks.Gamma47B
namespace Brent.Paper2.Orbit
open Brent.PackedRank

private def checkedTrace : (p : BinaryPoint) → Trace 142 2256 139
  | .at47 => witness_at47
  | .km47 => witness_km47
  | .c3 => witness_c3
  | .c4 => witness_c4
  | .c5 => witness_c5
  | .gamma47B => witness_gamma47B

private theorem orbit_steps (p : BinaryPoint) :
    ∀ i, checkStep 2 (original p) (checkedTrace p) i = true := by cases p <;> first
  | exact orbit_at47_steps
  | exact orbit_km47_steps
  | exact orbit_c3_steps
  | exact orbit_c4_steps
  | exact orbit_c5_steps
  | exact orbit_gamma47B_steps
private theorem orbit_pivots (p : BinaryPoint) :
    ∀ i, checkPivot 2 (checkedTrace p) i = true := by cases p <;> first
  | exact orbit_at47_pivots
  | exact orbit_km47_pivots
  | exact orbit_c3_pivots
  | exact orbit_c4_pivots
  | exact orbit_c5_pivots
  | exact orbit_gamma47B_pivots
private theorem orbit_cover (p : BinaryPoint) :
    ∀ i, checkCover (checkedTrace p) i = true := by cases p <;> first
  | exact orbit_at47_cover
  | exact orbit_km47_cover
  | exact orbit_c3_cover
  | exact orbit_c4_cover
  | exact orbit_c5_cover
  | exact orbit_gamma47B_cover
private theorem orbit_order (p : BinaryPoint) :
    ∀ i, checkOrder (checkedTrace p) i = true := by cases p <;> first
  | exact orbit_at47_order
  | exact orbit_km47_order
  | exact orbit_c3_order
  | exact orbit_c4_order
  | exact orbit_c5_order
  | exact orbit_gamma47B_order

theorem orbit_rank (p : BinaryPoint) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (coefficient (binary p)))) = 139 := by
  have h := rank_of_checks (p := 2) (by decide) (variableNumber 47) (original p)
    (checkedTrace p) (orbit_steps p) (orbit_pivots p) (orbit_cover p)
    (order_of_checks _ (orbit_order p))
  have he (g : Generator 47) : SparseRow.decode (K := ZMod 2)
      (fun x : Variable Vertex Term47 => (variableNumber 47 x).val) (original p g) =
      coefficient (binary p) g := by
    funext x
    rw [SparseRow.decode,original_correct]
    exact (coefficient_map (Int.castRingHom (ZMod 2)) (binaryInt p) g x).symm
  simpa only [he] using h


end Brent.Paper2.Orbit
