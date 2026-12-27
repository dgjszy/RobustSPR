import Lean
import SPR.N7.EndpointCertificate.BernsteinDenseCaches
import SPR.N7.EndpointCertificate.BernsteinDenseStrictChecks

/-!
# Staged kernel arithmetic for exact strict Bernstein certificates

Each cached matrix and tensor stage receives its own closed
reflexivity proof. The final two checks share the same
verified integer tensor.
-/

namespace SPR.N7.EndpointCertificate

open Lean Meta Elab Tactic

private instance : ToExpr Term where
  toTypeExpr := mkConst ``Term
  toExpr t := mkApp2 (mkConst ``Term.mk) (toExpr t.index) (toExpr t.coeff)

private unsafe def tensorKernelValue (α : Type) [ToExpr α] (decl : Name) (e : Expr) :
    MetaM (Expr × Expr) := do
  let value := toExpr (← evalExpr α (toTypeExpr (α := α)) e)
  let lemmaName ← mkFreshUserName (decl ++ `_tensorValue)
  addDecl (.thmDecl {
    name := lemmaName, levelParams := [], type := ← mkEq e value, value := ← mkEqRefl value
  })
  return (value, mkConst lemmaName)

private unsafe def checkTensorStage (decl : Name) (axis D n deg T hT : Expr) :
    MetaM (Expr × Expr) := do
  let matrix := mkApp2 (mkConst ``axisMatrix) D n
  let (M, hM) ← tensorKernelValue (Array (Array ℕ)) decl matrix
  let (value, he) ← tensorKernelValue DyadicTensor decl
    (mkApp4 (mkConst ``tensorTransform) axis M deg T)
  let changeM ← withLocalDeclD `M (← inferType M) fun m ↦ do
    let f ← mkLambdaFVars #[m] (mkApp3 (mkConst ``tensorTransform) axis m deg)
    mkCongrArg f hM
  let h ← mkCongr changeM hT
  return (value, ← mkEqTrans h he)

private unsafe def exactTensor (decl : Name) (D deg p : Expr) : MetaM (Expr × Expr) := do
  let terms := mkApp (mkConst ``PowerBasis.terms) (mkApp (mkConst ``PowerBasis.trim) p)
  let (ts, hts) ← tensorKernelValue (List Term) decl terms
  let input := mkApp (mkConst ``inputTensor) deg
  let (T, ht) ← tensorKernelValue DyadicTensor decl (mkApp input ts)
  let hT ← mkEqTrans (← mkCongrArg input hts) ht
  let (A, hA) ← checkTensorStage decl (mkConst ``Axis.first)
    (mkApp (mkConst ``DyadicCube.first) D) (mkProj ``Prod 0 deg) deg T hT
  let (B, hB) ← checkTensorStage decl (mkConst ``Axis.second)
    (mkApp (mkConst ``DyadicCube.second) D) (mkProj ``Prod 0 (mkProj ``Prod 1 deg)) deg A hA
  checkTensorStage decl (mkConst ``Axis.third)
    (mkApp (mkConst ``DyadicCube.third) D) (mkProj ``Prod 1 (mkProj ``Prod 1 deg)) deg B hB

private def tensorCheckTrue (op value equality : Expr) : MetaM Expr := do
  let he ← mkCongrArg op equality
  let answer := mkConst ``Bool.true
  let h := mkExpectedPropHint (← mkEqRefl answer) (← mkEq (mkApp op value) answer)
  mkEqTrans he h

/-- Check nonpositive controls and strictness on all relevant faces
using the cached tensor attached to the same dyadic subcube. -/
syntax (name := verifyTensorSigns) "verify_tensor_signs" : tactic

@[tactic verifyTensorSigns]
unsafe def evalVerifyTensorSigns : Tactic := fun _ ↦ withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``And 2 do throwError "expected two exact dense sign checks"
  let left := target.getArg! 0
  let right := target.getArg! 1
  let some (_, nonpos, _) := left.eq? | throwError "expected a nonpositivity check"
  let some (_, strict, _) := right.eq? | throwError "expected a relative face check"
  unless nonpos.isAppOfArity ``checkDyadicDenseNonpos 2 &&
      strict.isAppOfArity ``checkDenseStrictFaces 3 do
    throwError "expected the nonpositivity and strict relative face checks"
  let cached := nonpos.getArg! 0
  unless cached.isAppOfArity ``cachedDenseTensor 3 do throwError "expected the cached tensor"
  let D := cached.getArg! 0
  let deg := cached.getArg! 1
  let p := cached.getArg! 2
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "expected a fixed exact certificate"
  let (T, hT) ← exactTensor decl D deg p
  let opNonpos ← withLocalDeclD `T (toTypeExpr (α := DyadicTensor)) fun v ↦
    mkLambdaFVars #[v] (mkApp2 (mkConst ``checkDyadicDenseNonpos) v deg)
  let opStrict ← withLocalDeclD `T (toTypeExpr (α := DyadicTensor)) fun v ↦
    mkLambdaFVars #[v] (mkApp3 (mkConst ``checkDenseStrictFaces) v deg (strict.getArg! 2))
  let h₁ ← tensorCheckTrue opNonpos T hT
  let h₂ ← tensorCheckTrue opStrict T hT
  goal.assign (mkApp4 (mkConst ``And.intro) left right h₁ h₂)
  replaceMainGoal []

end SPR.N7.EndpointCertificate
