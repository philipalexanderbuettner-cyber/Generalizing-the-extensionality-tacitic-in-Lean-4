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
abbrev patternPool := List (TSyntax `rintroPat)

/-- Checks if given `ty` is an existential. If it is `some n` is returned otherwise nothing -/
def existsBinderName? (ty : Expr) : Option Name :=
  if ty.isAppOf ``Exists then
    match ty.appArg! with
    | .lam n .. => some n
    | _ => none
  else none

/-- Next user-given name, or a fresh name based on `fallback`. -/
def nextPattern (pool : patternPool) :
    Option (TSyntax `rintroPat) × patternPool :=
  match pool with
  | [] => (none, [])
  | p :: ps => (some p, ps)

/-- Split the goal `A ∧ B` and run `k` on each part; every part sees the same names. -/
def splitAnd (k : TacticM Unit) : TacticM Unit := do
  let rest := (← getGoals).drop 1
  let gs ← (← getMainGoal).apply (mkConst ``And.intro)
  let mut out : List MVarId := []

  for g in gs do
    setGoals [g]
    k
    out := out ++ (← getGoals)

  setGoals (out ++ rest)

/-- Repeatedly uses `obtain ⟨x, h⟩ := h` as long as the hypothesis is an `∃` statement. -/
partial def destructExists (pool : patternPool) (n : Name) (fuel : Nat := 8) :
    TacticM patternPool := do
  if fuel == 0 || (← getGoals).isEmpty then return pool
  let name? ← withMainContext do
    match (← getLCtx).findFromUserName? n with
    | none => return none
    | some d => return existsBinderName? (← instantiateMVars d.type)
  let some fallback := name? | return pool
  let (pattern?, remaining) := nextPattern pool
  let pattern ← match pattern? with
    | some p => pure p
    | none => pure (mkIdent fallback)
  let rcasesPattern : TSyntax `rcasesPat := ⟨pattern.raw⟩
  evalTactic (← `(tactic| rcases $(mkIdent n):ident with ⟨$rcasesPattern:rcasesPat, $(mkIdent n):ident⟩))
  destructExists remaining n (fuel - 1)

/-- Introduce `∀` binders, splitting conjunctions on the way. -/
partial def introVars (pool : patternPool) : Nat → TacticM patternPool
  | 0 => pure pool
  | fuel + 1 => do
      if (← getGoals).isEmpty then
        return pool

      let t ← withMainContext getMainTarget

      if t.isForall then
        match pool with
        | p :: ps =>
            evalTactic (← `(tactic| rintro $p:rintroPat))
            introVars ps fuel
        | [] =>
            let x := mkIdent ((← getLCtx).getUnusedName t.bindingName!)
            evalTactic (← `(tactic| intro $x:ident))
            introVars [] fuel
      else if t.isAppOf ``And then
        let _ ← splitAnd (introVars pool fuel *> pure ())
        return pool
      else
        return pool


end Gext
