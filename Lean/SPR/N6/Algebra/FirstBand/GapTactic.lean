import SPR.N6.Algebra.FirstBand.GapPolynomial
import Lean.Elab.Tactic

/-!
# Quoting the actual first-band polynomial

The tactic translates the goal's six variables and ring operations into the
syntax of the coefficient theorem. Definitional equality with the original
goal is checked when applying the theorem. Unsupported operations are errors.
-/
open Lean Meta Elab Tactic

namespace SPR.N6.FirstBand.GapPolynomial

private partial def quoteRing (vars : Array Lean.Expr) (input : Lean.Expr) : MetaM Lean.Expr := do
  let x := input.consumeMData
  if let some i := vars.idxOf? x then
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.var) (toExpr i)
  let args := x.getAppArgs
  let name := x.getAppFn.constName?
  if name == some ``OfNat.ofNat then
    let some n ← getNatValue? args[1]! | throwError "Expected a numeral in {x}"
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.num) (toExpr (Int.ofNat n))
  if name == some ``Neg.neg then
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.neg) (← quoteRing vars args.back!)
  if name == some ``HPow.hPow then
    let some n ← getNatValue? args.back! | throwError "Expected a natural exponent in {x}"
    return mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.pow)
      (← quoteRing vars args[args.size - 2]!) (toExpr n)
  for (op, constructor) in #[(``HAdd.hAdd, ``Lean.Grind.CommRing.Expr.add),
      (``HSub.hSub, ``Lean.Grind.CommRing.Expr.sub),
      (``HMul.hMul, ``Lean.Grind.CommRing.Expr.mul)] do
    if name == some op then
      return mkApp2 (mkConst constructor)
        (← quoteRing vars args[args.size - 2]!) (← quoteRing vars args.back!)
  if let some c := name then
    if (`SPR.N6.FirstBand).isPrefixOf c then
      if let some y ← unfoldDefinition? x true then return ← quoteRing vars y
  throwError "Unsupported operation in first-band polynomial: {x}"

/-- Quote the positive gaps in mixed-radix order, then discharge the closed integer checks. -/
elab "first_band_positive" xs:ident,+ : tactic => withMainContext do
  let vars ← xs.getElems.mapM fun x => do
    return (← getLocalDeclFromUserName x.getId).toExpr
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let q ← quoteRing vars target.getAppArgs.back!
  let criterion ← mkAppM ``positive (#[q] ++ vars)
  let pending ← withTransparency .all <| goal.apply criterion
  replaceMainGoal pending
  evalTactic (← `(tactic| all_goals first | assumption | decide +kernel))

end SPR.N6.FirstBand.GapPolynomial
