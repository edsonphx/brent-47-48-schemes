import Brent.Paper2.Nonlinear.DonorPackedFrame
import Brent.Paper2.Nonlinear.DonorPackedBatch
import Brent.Paper2.Nonlinear.DonorPackedInventory
import Lean.Elab.Tactic.Decide

/-! Donor-local reflection into the Lean-only source coefficient compiler.
The reifier checks definitional equality with the original scalar goal;
all closed numerical premises are checked by the kernel. -/
namespace Brent.Paper2.Nonlinear.DonorPackedTactic
open Lean Meta Elab Tactic
open Brent.Paper2.Archive
open SparseExpression (Expression)

private def finLiteral (n i : Nat) : MetaM Expr := do
  let ni := mkNatLit i
  let nn := mkNatLit n
  let proof ← mkDecideProof (← mkLt ni nn)
  mkAppOptM ``Fin.mk #[some nn,some ni,some proof]

private abbrev ReifyM := StateRefT (ExprMap Expr) MetaM

mutual
private partial def reify (xs atoms : Array Expr) (e : Expr) : ReifyM Expr :=
    withIncRecDepth do
  let e := e.consumeMData
  let cache : ExprMap Expr ← get
  if let some result := cache[e]? then return result
  let result ← reifyUncached xs atoms e
  modify fun (cache : ExprMap Expr) => cache.insert e result
  return result

private partial def reifyUncached (xs atoms : Array Expr) (e : Expr) : ReifyM Expr := do
  for i in [:xs.size] do
    if e==xs[i]! then
      return atoms[i]!
  let n := mkNatLit 6
  match_expr e with
  | OfNat.ofNat _ a _ =>
    let some a ← getNatValue? a | throwError "Expected a natural numeral: {e}"
    if a==0 then return mkApp (mkConst ``Expression.zero) n
    if a==1 then return mkApp (mkConst ``Expression.one) n
    return mkApp2 (mkConst ``Expression.natural) n (mkNatLit a)
  | Zero.zero _ _ => return mkApp (mkConst ``Expression.zero) n
  | One.one _ _ => return mkApp (mkConst ``Expression.one) n
  | HAdd.hAdd _ _ _ _ a b =>
    return mkApp3 (mkConst ``Expression.add) n (← reify xs atoms a) (← reify xs atoms b)
  | HSub.hSub _ _ _ _ a b =>
    return mkApp3 (mkConst ``Expression.subtract) n (← reify xs atoms a) (← reify xs atoms b)
  | HMul.hMul _ _ _ _ a b =>
    return mkApp3 (mkConst ``Expression.multiply) n (← reify xs atoms a) (← reify xs atoms b)
  | Neg.neg _ _ a => return mkApp2 (mkConst ``Expression.negate) n (← reify xs atoms a)
  | HPow.hPow _ _ _ _ a b =>
    let some b ← getNatValue? b | throwError "Expected a natural exponent: {e}"
    return mkApp3 (mkConst ``Expression.power) n (← reify xs atoms a) (mkNatLit b)
  | Add.add _ _ a b =>
    return mkApp3 (mkConst ``Expression.add) n (← reify xs atoms a) (← reify xs atoms b)
  | Sub.sub _ _ a b =>
    return mkApp3 (mkConst ``Expression.subtract) n (← reify xs atoms a) (← reify xs atoms b)
  | Mul.mul _ _ a b =>
    return mkApp3 (mkConst ``Expression.multiply) n (← reify xs atoms a) (← reify xs atoms b)
  | Pow.pow _ _ _ a b =>
    let some b ← getNatValue? b | throwError "Expected a natural exponent: {e}"
    return mkApp3 (mkConst ``Expression.power) n (← reify xs atoms a) (mkNatLit b)
  | _ =>
    for i in [:xs.size] do
      if ← isDefEq e xs[i]! then
        return atoms[i]!
    -- Weak-head reduction may expose the underlying class projections.
    -- Recognize them by definitional equality with the same ring operations.
    let type ← inferType e
    for (value,ctor) in #[(0,``Expression.zero),(1,``Expression.one)] do
      if ← isDefEq e (← mkNumeral type value) then
        return mkApp (mkConst ctor) n
    if e.isApp && e.appFn!.isApp then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      let ta ← inferType a
      let tb ← inferType b
      if (← isDefEq ta type) && (← isDefEq tb type) then
        for (op,ctor) in #[( ``HAdd.hAdd,``Expression.add),
            (``HSub.hSub,``Expression.subtract),(``HMul.hMul,``Expression.multiply)] do
          if ← isDefEq e (← mkAppM op #[a,b]) then
            return mkApp3 (mkConst ctor) n (← reify xs atoms a) (← reify xs atoms b)
      if (← isDefEq ta type) && (← isDefEq tb (mkConst ``Nat)) then
        if let some degree ← getNatValue? (← whnf b) then
          if ← isDefEq e (← mkAppM ``HPow.hPow #[a,b]) then
            return mkApp3 (mkConst ``Expression.power) n (← reify xs atoms a) (mkNatLit degree)
      if (← isDefEq ta (mkConst ``Nat)) && (← isDefEq tb type) then
        if let some degree ← getNatValue? (← whnf a) then
          if ← isDefEq e (← mkAppM ``HPow.hPow #[b,a]) then
            return mkApp3 (mkConst ``Expression.power) n (← reify xs atoms b) (mkNatLit degree)
    if e.isApp then
      let a := e.appArg!
      if ← isDefEq (← inferType a) type then
        if ← isDefEq e (← mkAppM ``Neg.neg #[a]) then
          return mkApp2 (mkConst ``Expression.negate) n (← reify xs atoms a)
      if let some value ← getNatValue? (← whnf a) then
        if ← isDefEq e (← mkNumeral type value) then
          return mkApp2 (mkConst ``Expression.natural) n (mkNatLit value)
    let reduced ← withTransparency .default <| whnf e
    if reduced != e then return ← reify xs atoms reduced
    throwError "Unsupported sparse polynomial expression: {e}"
end

syntax (name := donorPackedRing) "donor_packed_ring" "(" term ")" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| donor_packed_ring ($slots) [$xs,*]) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let_expr Eq type lhs rhs := target | throwError "Expected an equality"
    let xs ← xs.getElems.mapM fun stx => Term.elabTermEnsuringType stx type
    let xs ← xs.mapM instantiateMVars
    if xs.size != 6 then throwError "donor_packed_ring expects A,T,z,w,s,r in that order"
    let inventory ← instantiateMVars (← Term.elabTerm slots none)
    let atoms ← xs.mapIdxM fun i _ => do
      mkAppM ``Expression.atom #[← finLiteral 6 i]
    IO.eprintln "Reflecting the scalar expressions"
    let ((left,right),cache) ← (do
      let left ← reify xs atoms lhs
      let right ← reify xs atoms rhs
      pure (left,right) : StateRefT (ExprMap Expr) MetaM (Expr × Expr)).run {}
    IO.eprintln s!"Packed expression reflection completed ({cache.size} distinct expressions)"
    let padded := xs ++ Array.replicate (6-xs.size) (← mkNumeral type 0)
    let values ← mkListLit type padded.toList
    let coordinates ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 6)) fun i => do
      mkLambdaFVars #[i] (← mkAppM ``List.get #[values,i])
    let premise ← mkEq (← mkAppM ``DonorPackedFrame.checkWithSlots #[inventory,left,right]) (mkConst ``Bool.true)
    let certificate ← mkFreshExprMVar premise
    let proof ← mkAppM ``DonorPackedFrame.equal_of_checkWithSlots #[coordinates,inventory,left,right,certificate]
    unless ← isDefEq (← inferType proof) target do
      throwError "The reified expression does not definitionally recover the original equality\n{← inferType proof}\n{target}"
    goal.assign proof
    replaceMainGoal [certificate.mvarId!]
    logInfo m!"Exact Lean-packed donor certificate: checking {xs.size} variables in the kernel"
    IO.eprintln "Checking the closed source-coefficient certificate in the kernel"
    evalTactic (← `(tactic| decide +kernel))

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

end Brent.Paper2.Nonlinear.DonorPackedTactic
