
import Mathlib

set_option linter.style.emptyLine false

/-!
Minimal implementation inspects the current goal and hypothesis and
identifies whether it is an equality.
-/

open Lean Elab Tactic Meta


elab "gext" : tactic => withMainContext do

--getting the hypothesis
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    logInfo m! "Hypothesis {decl.userName} : {← ppExpr type}"
    match type with
    | .app (.app (.app (.const ``Eq _) ty) ls) rs =>
        logInfo m!"Equality in {← ppExpr ty} : {← ppExpr ls} = {← ppExpr rs}"
    | _ =>
        logInfo m!"The hypothesis not an equality"
--getting the goal
  let target ← getMainTarget

  logInfo m!"Current target: {← ppExpr target}"

  match target with
  | .app (.app (.app (.const ``Eq _) type) ls) rs =>
      logInfo m!"Equality type: {← ppExpr type}"
      logInfo m!"Left side: {← ppExpr ls}"
      logInfo m!"Right side: {← ppExpr rs}"
  | _ =>
      logInfo "The goal is not an equality."

example (f g : Nat → Nat) : f ≠  g := by
  gext
  sorry
