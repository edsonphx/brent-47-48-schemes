import Brent.Paper2.Nonlinear.DonorPackedFrame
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

end Brent.Paper2.Nonlinear.DonorPackedTactic
