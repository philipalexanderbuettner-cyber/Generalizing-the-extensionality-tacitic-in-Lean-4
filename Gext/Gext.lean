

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
private def inspectExpr (label : MessageData) (expr : Expr) :
    TacticM Unit := do

  let expr ← instantiateMVars expr

  logInfo m!"{label}: {← ppExpr expr}"

  match expr with
  | .app (.app (.app (.const ``Eq _) ty) ls) rs =>
      logInfo m!"Recognized equality"
      logInfo m!"  Type:  {← ppExpr ty}"
      logInfo m!"  Left:  {← ppExpr ls}"
      logInfo m!"  Right: {← ppExpr rs}"
  | _ =>
      logInfo m!"Not a equality expression"

private def inspectHypotheses : TacticM Unit := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then
      continue

    inspectExpr
      m!"Hypothesis {decl.userName}"
      decl.type

private def inspectGoal : TacticM Unit := do
  let target ← getMainTarget
  inspectExpr "Current goal" target

elab "gext" : tactic => withMainContext do
  inspectHypotheses
  inspectGoal


elab "gext" " at " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  inspectExpr m!"Hypothesis {decl.userName}" decl.type

--Test
example (f g : Nat → Nat) (h : f ≠ g) :
    ∃ x, f x ≠ g x := by

  gext at h

  -- The transformation are still manual
  rw [Ne] at h
  rw [funext_iff] at h
  push Not at h

  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩
