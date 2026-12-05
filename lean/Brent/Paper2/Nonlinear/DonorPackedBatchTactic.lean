import Brent.Paper2.Nonlinear.DonorPackedTactic
import Brent.Paper2.Nonlinear.DonorPackedBatch
import Brent.Paper2.Nonlinear.DonorPackedInventory

/-! The experimental global tactic has its own dependency cone.
The independent per-entry checker can compile and be benchmarked even
when the global candidate is unavailable. -/
namespace Brent.Paper2.Nonlinear.DonorPackedBatchTactic
open Lean Meta Elab Tactic
open Brent.Paper2.Archive
open SparseExpression (Expression)
open DonorPackedTactic (finLiteral ReifyM reify)

/-- Reflect all sixteen scalar residual goals together. The sole closed
premise is the global Lean check; each goal is recovered definitionally
from its corresponding indexed job. No result computed by the elaborator
is accepted as a proof of the closed premise. -/
syntax (name := donorPackedBatch) "donor_packed_batch" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| donor_packed_batch [$xs,*]) => do
    let goals ← getGoals
    unless goals.length == 16 do
      throwError "Expected exactly sixteen row-major matrix entry goals, got {goals.length}"
    let first := goals.head!
    first.withContext do
      let target ← instantiateMVars (← first.getType)
      let_expr Eq type _ _ := target | throwError "Expected scalar equality"
      let xs ← xs.getElems.mapM fun stx => Term.elabTermEnsuringType stx type
      let xs ← xs.mapM instantiateMVars
      unless xs.size == 6 do
        throwError "donor_packed_batch expects A,T,z,w,s,r"
      let atoms ← xs.mapIdxM fun i _ => mkAppM ``Expression.atom #[← finLiteral 6 i]
      let ((jobs, proofs), cache) ← (do
        let mut jobs : Array Expr := #[]
        let mut proofs : Array (MVarId × Expr) := #[]
        for (g,i) in goals.zipIdx do
          let target ← instantiateMVars (← g.getType)
          let_expr Eq ty lhs rhs := target | throwError "Expected scalar equality"
          unless ← isDefEq ty type do throwError "Nonuniform scalar goal type"
          let left ← reify xs atoms lhs
          let right ← reify xs atoms rhs
          let slots ← mkAppM ``DonorPackedInventory.slots #[← finLiteral 16 i]
          let job ← mkAppM ``DonorPackedBatch.Job.mk #[slots,left,right]
          jobs := jobs.push job
          proofs := proofs.push (g,target)
        pure (jobs,proofs) : ReifyM (Array Expr × Array (MVarId × Expr))).run {}
      let jobList ← mkListLit (mkConst ``DonorPackedBatch.Job) jobs.toList
      let values ← mkListLit type xs.toList
      let coordinates ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 6)) fun i => do
        mkLambdaFVars #[i] (← mkAppM ``List.get #[values,i])
      let premise ← mkEq (← mkAppM ``DonorPackedBatch.check #[jobList]) (mkConst ``Bool.true)
      let certificate ← mkFreshExprMVar premise
      for i in [:proofs.size] do
        let (g,target) := proofs[i]!
        g.withContext do
          let proof ← mkAppM ``DonorPackedBatch.equal_of_check_get
            #[coordinates,jobList,← finLiteral 16 i,certificate]
          unless ← isDefEq (← inferType proof) target do
            throwError "Global reified entry {i} does not definitionally recover its original equality"
          g.assign proof
      setGoals [certificate.mvarId!]
      logInfo m!"Global packed donor DAG: {jobs.size} matrix entries, {cache.size} reflected expressions; checking all coefficients and complement in the kernel"
      evalTactic (← `(tactic| decide +kernel))

end Brent.Paper2.Nonlinear.DonorPackedBatchTactic
