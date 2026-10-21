module

import Mathlib

open Lean Elab Tactic Meta

/-!
Minimal implementation inspects the current goal and
identify whether it is an equality.
-/

elab "gext" : tactic => withMainContext do
  let target ← getMainTarget

  logInfo m!"Current target: {← ppExpr target}"

  match target with
  | .app (.app (.app (.const ``Eq _) type) ls) rs =>
      logInfo m!"Equality type: {← ppExpr type}"
      logInfo m!"Left side: {← ppExpr ls}"
      logInfo m!"Right side: {← ppExpr rs}"
  | _ =>
      logInfo "The goal is not an equality."

example (f g : Nat → Nat) : f = g := by
  gext
  sorry
