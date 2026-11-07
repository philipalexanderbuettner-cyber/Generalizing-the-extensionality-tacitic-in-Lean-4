
import Mathlib

set_option linter.style.emptyLine false

open Lean Elab Tactic Meta

/-!
  Inspect the current goal.
  Inspect local hypotheses.
  Recognize direct equalities.
  Prepare for automatic selection of registered ext lemmas.

  Only inspects expressions.
  Doesnt modify the proofs state.
-/
partial def inspectExpr (expr : Expr) :
    TacticM (Array (Expr × Expr × Expr)) := do
  let expr ← instantiateMVars expr

  match expr with
  | .app (.app (.app (.const ``Eq _) ty) ls) rs =>
      logInfo m!"Recognized Equality"
      logInfo m!"  Type : {← ppExpr ty}"
      logInfo m!"  Left : {← ppExpr ls}"
      logInfo m!"  Right : {← ppExpr rs}"

      return #[(ty, ls, rs)]

  | .app fn arg =>
      let foundFn ← inspectExpr fn
      let foundArg ← inspectExpr arg
      return foundFn ++ foundArg

  | .lam _ ty body _ =>
      let foundTy ← inspectExpr ty
      let foundBody ← inspectExpr body
      return foundTy ++ foundBody

  | .forallE _ ty body _ =>
      let foundTy ← inspectExpr ty
      let foundBody ← inspectExpr body
      return foundTy ++ foundBody

  | .letE _ ty val body _ =>
      let foundTy ← inspectExpr ty
      let foundVal ← inspectExpr val
      let foundBody ← inspectExpr body
      return foundTy ++ foundVal ++ foundBody

  | .mdata _ body =>
      inspectExpr body

  | .proj _ _ body =>
      inspectExpr body

  | _ =>
      return #[]

private def inspectHypotheses : TacticM Unit := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then
      continue

    logInfo m!"Inspecting hypothesis {decl.userName}"
    let found ← inspectExpr decl.type
    logInfo m!"  Found {found.size} equality/equalities in the hypothesis"

private def inspectGoal : TacticM Unit := do
  let target ← getMainTarget

  logInfo m!"Inspecting goal"

  let found ← inspectExpr target

  logInfo m!"Found {found.size} equality/equalities in the goal"

elab "gext" loc:(location) : tactic => withMainContext do

  match loc with
  | Location.targets targets includeGoal =>
      for h in targets do
        let hName := h.getId
        let decl ← getLocalDeclFromUserName hName
        let found ← inspectExpr decl.type
        logInfo m!"Found {found.size} equalities in hypothesis {hName}"

      transform loc

  | Location.wildcard =>
      transform loc

def transform (loc : Syntax) : TacticM Unit := do
  evalTactic (← `(tactic| rw [Ne] at $loc))
  evalTactic (← `(tactic| rw [funext_iff] at $loc))
  evalTactic (← `(tactic| push Not at $loc))

example (f g : Nat → Nat) (h : f ≠ g) :
    ∃ x, f x ≠ g x := by
  gext at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩

example (f g : Nat → Nat) (h : ∀ x, f x = g x) :
    f = g := by
  funext x
  exact h x

example (f g : Nat → Nat) (h : f ≠ g) :
    ∃ x, f x ≠ g x := by
  rw [Ne] at h
  rw [funext_iff] at h
  push Not at h
  guard_hyp h : ∃ x, f x ≠ g x
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩
