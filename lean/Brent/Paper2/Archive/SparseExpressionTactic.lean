import Brent.Paper2.Archive.SparseExpression
import Lean.Elab.Tactic.Decide

/-! Reification into the proved sparse-expression frontend. The resulting
closed certificate is checked by `decide +kernel`; this tactic never adds
a native-decision axiom or treats an external calculation as a proof. -/
namespace Brent.Paper2.Archive.SparseExpression
open Lean Meta Elab Tactic

private def finLiteral (n i : Nat) : MetaM Expr := do
  let ni := mkNatLit i
  let nn := mkNatLit n
  let proof ← mkDecideProof (← mkLt ni nn)
  mkAppOptM ``Fin.mk #[some nn,some ni,some proof]

private partial def reify (xs : Array Expr) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  for i in [:xs.size] do
    if e==xs[i]! then
      return ← mkAppM ``Expression.atom #[← finLiteral xs.size i]
  let n := mkNatLit xs.size
  match_expr e with
  | OfNat.ofNat _ a _ =>
    let some a ← getNatValue? a | throwError "Expected a natural numeral: {e}"
    if a==0 then return mkApp (mkConst ``Expression.zero) n
    if a==1 then return mkApp (mkConst ``Expression.one) n
    return mkApp2 (mkConst ``Expression.natural) n (mkNatLit a)
  | Zero.zero _ _ => return mkApp (mkConst ``Expression.zero) n
  | One.one _ _ => return mkApp (mkConst ``Expression.one) n
  | HAdd.hAdd _ _ _ _ a b =>
    return ← mkAppM ``Expression.add #[← reify xs a,← reify xs b]
  | HSub.hSub _ _ _ _ a b =>
    return ← mkAppM ``Expression.subtract #[← reify xs a,← reify xs b]
  | HMul.hMul _ _ _ _ a b =>
    return ← mkAppM ``Expression.multiply #[← reify xs a,← reify xs b]
  | Neg.neg _ _ a => return ← mkAppM ``Expression.negate #[← reify xs a]
  | HPow.hPow _ _ _ _ a b =>
    let some b ← getNatValue? b | throwError "Expected a natural exponent: {e}"
    return ← mkAppM ``Expression.power #[← reify xs a,mkNatLit b]
  | Add.add _ _ a b =>
    return ← mkAppM ``Expression.add #[← reify xs a,← reify xs b]
  | Sub.sub _ _ a b =>
    return ← mkAppM ``Expression.subtract #[← reify xs a,← reify xs b]
  | Mul.mul _ _ a b =>
    return ← mkAppM ``Expression.multiply #[← reify xs a,← reify xs b]
  | Pow.pow _ _ _ a b =>
    let some b ← getNatValue? b | throwError "Expected a natural exponent: {e}"
    return ← mkAppM ``Expression.power #[← reify xs a,mkNatLit b]
  | _ =>
    for i in [:xs.size] do
      if ← isDefEq e xs[i]! then
        return ← mkAppM ``Expression.atom #[← finLiteral xs.size i]
    throwError "Unsupported sparse polynomial expression: {e}"

syntax (name := sparseRing) "sparse_ring" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| sparse_ring [$xs,*]) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let_expr Eq type lhs rhs := target | throwError "Expected an equality"
    let xs ← xs.getElems.mapM fun stx => Term.elabTermEnsuringType stx type
    let xs ← xs.mapM instantiateMVars
    let left ← reify xs lhs
    let right ← reify xs rhs
    let values ← mkListLit type xs.toList
    let coordinates ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit xs.size)) fun i => do
      mkLambdaFVars #[i] (← mkAppM ``List.get #[values,i])
    let encodedLeft ← mkAppM ``encode #[left]
    let encodedRight ← mkAppM ``encode #[right]
    let difference ← mkAppM ``List.append #[encodedLeft,← mkAppM ``SparseRat.neg #[encodedRight]]
    let premise ← mkEq (← mkAppM ``SparseRat.check #[difference]) (mkConst ``Bool.true)
    let certificate ← mkFreshExprMVar premise
    let proof ← mkAppM ``equal_of_check #[coordinates,left,right,certificate]
    unless ← isDefEq (← inferType proof) target do
      throwError "The reified expression does not definitionally recover the original equality\n{← inferType proof}\n{target}"
    goal.assign proof
    replaceMainGoal [certificate.mvarId!]
    logInfo m!"Sparse polynomial certificate: checking {xs.size} variables in the kernel"
    evalTactic (← `(tactic| decide +kernel))

end Brent.Paper2.Archive.SparseExpression
