import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.AuxLemma

/-! Direct trusted-kernel checking of closed definitional equalities.
The returned term refers only to an auxiliary theorem already accepted by
`addDecl`, using the same checked caching mechanism as `decide +kernel`. -/
namespace Brent.Paper2.Archive

open Lean Meta Elab Tactic

elab "kernel_rfl" : tactic => do
  closeMainGoalUsing `kernel_rfl fun target _ => do
    let target ← instantiateMVars target
    if target.hasFVar || target.hasMVar then
      throwError "kernel_rfl requires a closed equality"
    if !(collectLevelParams {} target).params.isEmpty then
      throwError "kernel_rfl requires a universe-closed equality"
    let some (_, _, rhs) := target.eq? |
      throwError "kernel_rfl requires an equality"
    let proof ← mkEqRefl rhs
    let name ← withOptions (Elab.async.set · false) do
      mkAuxLemma [] target proof
    return mkConst name

end Brent.Paper2.Archive
