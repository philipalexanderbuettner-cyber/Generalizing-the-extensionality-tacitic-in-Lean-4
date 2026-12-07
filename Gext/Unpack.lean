/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public import Gext.Target

/-!
# Unpacking the results of `gext`

This file provides the steps that make the rewritten statements usable in a proof. `Gext.destructExists`
splits a hypothesis `h : ∃ x, p x` into a variable `x` and `h : p x`, and `Gext.introVars`
introduces the goals variables `∀ x, p x`. If the goal is a conjunction, `Gext.splitAnd`
splits it and treats each part on their own. Variable names come from `Gext.NamePool`, the
names the user gave (as in `gext x y`), and fall back to the statements binder names.

## Implementation notes

The `NamePool` is a mutable list shared by all steps, so each step can take the next name
without passing the list along. `Gext.splitAnd` restores the pool before each
part of a conjunction, so that every part utilizes the same names.
-/

public section

open Lean Meta Elab Tactic

namespace Gext

/-- Names the user gave `gext x y` They are used up in order. -/
abbrev NamePool := IO.Ref (List Ident)

/-- Checks if given `ty` is an existential. If it is `some n` is returned otherwise nothing -/
def existsBinderName? (ty : Expr) : Option Name :=
  if ty.isAppOf ``Exists then
    match ty.appArg! with
    | .lam n .. => some n
    | _ => none
  else none

/-- Next user-given name, or a fresh name based on `fallback`. -/
def nextName (pool : NamePool) (fallback : Name) : TacticM Ident := do
  let given ← pool.modifyGet fun
    | [] => (none, [])
    | x :: xs => (some x, xs)
  match given with
  | some id => return id
  | none =>
    withMainContext do
      return mkIdent ((← getLCtx).getUnusedName fallback.eraseMacroScopes)

/-- Split the goal `A ∧ B` and run `k` on each part; every part sees the same names. -/
def splitAnd (pool : NamePool) (k : TacticM Unit) : TacticM Unit := do
  let rest := (← getGoals).tail
  let saved ← pool.get
  let gs ← (← getMainGoal).apply (mkConst ``And.intro)
  let mut out : List MVarId := []
  for g in gs do
    pool.set saved
    setGoals [g]
    k
    out := out ++ (← getGoals)
  setGoals (out ++ rest)

/-- Repeatedly uses `obtain ⟨x, h⟩ := h` as long as the hypothesis is an `∃` statement. -/
partial def destructExists (pool : NamePool) (n : Name) (fuel : Nat := 8) :
    TacticM Unit := do
  if fuel == 0 || (← getGoals).isEmpty then return
  let name? ← withMainContext do
    match (← getLCtx).findFromUserName? n with
    | none => return none
    | some d => return existsBinderName? (← instantiateMVars d.type)
  let some w := name? | return
  let x ← nextName pool w
  evalTactic (← `(tactic| obtain ⟨$x:ident, $(mkIdent n):ident⟩ := $(mkIdent n):ident))
  destructExists pool n (fuel - 1)

/-- Introduce `∀` binders, splitting conjunctions on the way. -/
partial def introVars (pool : NamePool) : Nat → TacticM Unit
  | 0 => pure ()
  | fuel + 1 => do
    if (← getGoals).isEmpty then return
    let t ← withMainContext getMainTarget
    if t.isForall then
      let x ← nextName pool t.bindingName!
      evalTactic (← `(tactic| intro $x:ident))
      introVars pool fuel
    else if t.isAppOf ``And then
      splitAnd pool (introVars pool fuel)

end Gext
